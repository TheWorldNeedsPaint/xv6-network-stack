#include "net.h"

#include "defs.h"
#include "file.h"
#include "fs.h"
#include "memlayout.h"
#include "param.h"
#include "proc.h"
#include "riscv.h"
#include "sleeplock.h"
#include "spinlock.h"
#include "types.h"

// xv6's ethernet and IP addresses
static uint8 local_mac[ETHADDR_LEN] = {0x52, 0x54, 0x00, 0x12, 0x34, 0x56};
static uint32 local_ip = MAKE_IP_ADDR(10, 0, 2, 15);

// qemu host's ethernet address.
static uint8 host_mac[ETHADDR_LEN] = {0x52, 0x55, 0x0a, 0x00, 0x02, 0x02};

static struct spinlock netlock;

struct udp_packet {
  uint32 src_ip;
  uint16 src_port;
  int len;
  char *data;
};

struct udp_port {
  struct udp_packet packets[MAX_PACKETS];
  struct spinlock lock;
  int bound;
  int head, tail, count;
};

static struct udp_port ports[MAX_PORTS];

void netinit(void) {
  // initialize network here
  initlock(&netlock, "netlock");
  for (int i = 0; i < MAX_PORTS; i++) {
    ports[i].bound = 0;
    ports[i].head = ports[i].tail = ports[i].count = 0;
    initlock(&ports[i].lock, "udpport");
  }
}

//
// bind(int port)
// prepare to receive UDP packets address to the port,
// i.e. allocate any queues &c needed.
//
uint64 sys_bind(void) {
  //
  // Your code here.
  //
  int port;

  argint(0, &port);

  if (port < 0 || port >= MAX_PORTS) {
    return -1;
  }

  struct udp_port *pt = &ports[port];

  acquire(&pt->lock);
  if (pt->bound) {
    release(&pt->lock);
    return -1;
  }

  pt->bound = 1;
  pt->head = pt->tail = pt->count = 0;
  release(&pt->lock);

  return 0;
}

//
// unbind(int port)
// release any resources previously created by bind(port);
// from now on UDP packets addressed to port should be dropped.
//
uint64 sys_unbind(void) {
  //
  // Optional: Your code here.
  //

  int port;

  argint(0, &port);

  if (port < 0 || port >= MAX_PORTS) {
    return -1;
  }

  struct udp_port *pt = &ports[port];

  acquire(&pt->lock);
  if (!pt->bound) {
    release(&pt->lock);
    return -1;
  }

  uint64 cnt = pt->count;
  int idx = pt->head;

  release(&pt->lock);
  for (int i = 0; i < cnt; i++) {
    if (pt->packets[idx].data) {
      kfree(pt->packets[idx].data);
      pt->packets[idx].data = 0;
    }
    idx = (idx + 1) % MAX_PACKETS;
    
  }
  acquire(&pt->lock);

  pt->bound = 0;
  pt->head = pt->tail = pt->count = 0;
  release(&pt->lock);

  return 0;
}

//
// recv(int dport, int *src, short *sport, char *buf, int maxlen)
// if there's a received UDP packet already queued that was
// addressed to dport, then return it.
// otherwise wait for such a packet.
//
// sets *src to the IP source address.
// sets *sport to the UDP source port.
// copies up to maxlen bytes of UDP payload to buf.
// returns the number of bytes copied,
// and -1 if there was an error.
//
// dport, *src, and *sport are host byte order.
// bind(dport) must previously have been called.
//
uint64 sys_recv(void) {
  //
  // Your code here.
  //
  struct proc *p = myproc();
  int dport;
  uint64 src;
  uint64 sport;
  uint64 buf;
  int maxlen;

  argint(0, &dport);
  argaddr(1, &src);
  argaddr(2, &sport);
  argaddr(3, &buf);
  argint(4, &maxlen);

  if (dport < 0 || dport >= MAX_PORTS) {
    return -1;
  }

  struct udp_port *pt = &ports[dport];
  acquire(&pt->lock);

  if (!pt->bound) {
    release(&pt->lock);
    return -1;
  }

  while (pt->count == 0) {
    sleep((void *)pt, &pt->lock);
  }

  struct udp_packet *packet = &pt->packets[pt->head];

  if (copyout(p->pagetable, src, (char *)&packet->src_ip, sizeof(uint32)) < 0) {
    release(&pt->lock);
    return -1;
  }
  if (copyout(p->pagetable, sport, (char *)&packet->src_port, sizeof(uint16)) <
      0) {
    release(&pt->lock);
    return -1;
  }

  int length = packet->len;
  if (length > maxlen) {
    length = maxlen;
  }

  if (copyout(p->pagetable, buf, packet->data, length) < 0) {
    release(&pt->lock);
    return -1;
  }

  kfree(packet->data);
  pt->head = (pt->head + 1) % MAX_PACKETS;
  pt->count--;
  release(&pt->lock);

  return length;
}

// This code is lifted from FreeBSD's ping.c, and is copyright by the Regents
// of the University of California.
static unsigned short in_cksum(const unsigned char *addr, int len) {
  int nleft = len;
  const unsigned short *w = (const unsigned short *)addr;
  unsigned int sum = 0;
  unsigned short answer = 0;

  /*
   * Our algorithm is simple, using a 32 bit accumulator (sum), we add
   * sequential 16 bit words to it, and at the end, fold back all the
   * carry bits from the top 16 bits into the lower 16 bits.
   */
  while (nleft > 1) {
    sum += *w++;
    nleft -= 2;
  }

  /* mop up an odd byte, if necessary */
  if (nleft == 1) {
    *(unsigned char *)(&answer) = *(const unsigned char *)w;
    sum += answer;
  }

  /* add back carry outs from top 16 bits to low 16 bits */
  sum = (sum & 0xffff) + (sum >> 16);
  sum += (sum >> 16);
  /* guaranteed now that the lower 16 bits of sum are correct */

  answer = ~sum; /* truncate to 16 bits */
  return answer;
}

//
// send(int sport, int dst, int dport, char *buf, int len)
//
uint64 sys_send(void) {
  struct proc *p = myproc();
  int sport;
  int dst;
  int dport;
  uint64 bufaddr;
  int len;

  argint(0, &sport);
  argint(1, &dst);
  argint(2, &dport);
  argaddr(3, &bufaddr);
  argint(4, &len);

  int total = len + sizeof(struct eth) + sizeof(struct ip) + sizeof(struct udp);
  if (total > PGSIZE) return -1;

  char *buf = kalloc();
  if (buf == 0) {
    printf("sys_send: kalloc failed\n");
    return -1;
  }
  memset(buf, 0, PGSIZE);

  struct eth *eth = (struct eth *)buf;
  memmove(eth->dhost, host_mac, ETHADDR_LEN);
  memmove(eth->shost, local_mac, ETHADDR_LEN);
  eth->type = htons(ETHTYPE_IP);

  struct ip *ip = (struct ip *)(eth + 1);
  ip->ip_vhl = 0x45;  // version 4, header length 4*5
  ip->ip_tos = 0;
  ip->ip_len = htons(sizeof(struct ip) + sizeof(struct udp) + len);
  ip->ip_id = 0;
  ip->ip_off = 0;
  ip->ip_ttl = 100;
  ip->ip_p = IPPROTO_UDP;
  ip->ip_src = htonl(local_ip);
  ip->ip_dst = htonl(dst);
  ip->ip_sum = in_cksum((unsigned char *)ip, sizeof(*ip));

  struct udp *udp = (struct udp *)(ip + 1);
  udp->sport = htons(sport);
  udp->dport = htons(dport);
  udp->ulen = htons(len + sizeof(struct udp));

  char *payload = (char *)(udp + 1);
  if (copyin(p->pagetable, payload, bufaddr, len) < 0) {
    kfree(buf);
    printf("send: copyin failed\n");
    return -1;
  }

  e1000_transmit(buf, total);

  return 0;
}

void ip_rx(char *buf, int len) {
  // don't delete this printf
  static int seen_ip = 0;
  if (seen_ip == 0) printf("ip_rx: received an IP packet\n");
  seen_ip = 1;

  //
  // Your code here.
  //
  if (len < ETH_SIZE + IP_SIZE + UDP_SIZE) {
    return;
  }

  struct ip *iph = (struct ip *)(buf + ETH_SIZE);

  if (iph->ip_p != IPPROTO_UDP) {
    return;
  }

  struct udp *udph = (struct udp *)(buf + ETH_SIZE + IP_SIZE);
  char *payload = (buf + ETH_SIZE + IP_SIZE + UDP_SIZE);

  uint32 src_ip = ntohl(iph->ip_src);
  uint16 dport = ntohs(udph->dport);
  uint16 sport = ntohs(udph->sport);
  uint16 total_len = ntohs(udph->ulen);
  uint16 payload_len = total_len - UDP_SIZE;

  if (dport < 0 || dport >= MAX_PORTS) {
    return;
  }

  struct udp_port *pt = &ports[dport];

  acquire(&pt->lock);

  if (!pt->bound || pt->count == MAX_PACKETS) {
    release(&pt->lock);
    return;
  }

  char *data = kalloc();

  if (!data) {
    release(&pt->lock);
    return;
  }

  memmove(data, payload, payload_len);

  pt->packets[pt->tail].data = data;
  pt->packets[pt->tail].len = payload_len;
  pt->packets[pt->tail].src_ip = src_ip;
  pt->packets[pt->tail].src_port = sport;

  pt->tail = (pt->tail + 1) % MAX_PACKETS;
  pt->count++;

  release(&pt->lock);

  wakeup(pt);
}

//
// send an ARP reply packet to tell qemu to map
// xv6's ip address to its ethernet address.
// this is the bare minimum needed to persuade
// qemu to send IP packets to xv6; the real ARP
// protocol is more complex.
//
void arp_rx(char *inbuf) {
  static int seen_arp = 0;

  if (seen_arp) {
    return;
  }
  printf("arp_rx: received an ARP packet\n");
  seen_arp = 1;

  struct eth *ineth = (struct eth *)inbuf;
  struct arp *inarp = (struct arp *)(ineth + 1);

  char *buf = kalloc();
  if (buf == 0) panic("send_arp_reply");

  struct eth *eth = (struct eth *)buf;
  memmove(eth->dhost, ineth->shost,
          ETHADDR_LEN);  // ethernet destination = query source
  memmove(eth->shost, local_mac,
          ETHADDR_LEN);  // ethernet source = xv6's ethernet address
  eth->type = htons(ETHTYPE_ARP);

  struct arp *arp = (struct arp *)(eth + 1);
  arp->hrd = htons(ARP_HRD_ETHER);
  arp->pro = htons(ETHTYPE_IP);
  arp->hln = ETHADDR_LEN;
  arp->pln = sizeof(uint32);
  arp->op = htons(ARP_OP_REPLY);

  memmove(arp->sha, local_mac, ETHADDR_LEN);
  arp->sip = htonl(local_ip);
  memmove(arp->tha, ineth->shost, ETHADDR_LEN);
  arp->tip = inarp->sip;

  e1000_transmit(buf, sizeof(*eth) + sizeof(*arp));
}

void net_rx(char *buf, int len) {
  struct eth *eth = (struct eth *)buf;

  if (len >= sizeof(struct eth) + sizeof(struct arp) &&
      ntohs(eth->type) == ETHTYPE_ARP) {
    arp_rx(buf);
  } else if (len >= sizeof(struct eth) + sizeof(struct ip) &&
             ntohs(eth->type) == ETHTYPE_IP) {
    ip_rx(buf, len);
  }
  kfree(buf);
}
