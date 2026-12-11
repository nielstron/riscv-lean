/* mprotect, ppoll and sched_getaffinity, called directly. Prints every result; the affinity mask
   and its size depend on the machine, so only their validity is printed. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

static long sc(long n, long a, long b, long c, long d, long e) {
  long r = syscall(n, a, b, c, d, e);
  return r < 0 ? -errno : r;
}

int main(void) {
  /* mprotect */
  volatile char *p = mmap(0, 3 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { printf("mmap failed\n"); return 1; }
  p[0] = 1;
  printf("mprotect read-only: %ld\n", sc(SYS_mprotect, (long)p + 4096, 4096, PROT_READ, 0, 0));
  printf("read %d\n", p[4096]);
  printf("unaligned: %ld\n", sc(SYS_mprotect, (long)p + 1, 4096, PROT_READ, 0, 0));
  printf("length 0: %ld\n", sc(SYS_mprotect, (long)p, 0, PROT_READ, 0, 0));
  printf("unaligned length 0: %ld\n", sc(SYS_mprotect, (long)p + 3, 0, PROT_READ, 0, 0));
  printf("bad prot: %ld\n", sc(SYS_mprotect, (long)p, 4096, 0x40, 0, 0));
  printf("both grows: %ld\n", sc(SYS_mprotect, (long)p, 4096, PROT_READ | 0x01000000 | 0x02000000, 0, 0));
  printf("overflow: %ld\n", sc(SYS_mprotect, (long)p, -4096L, PROT_READ, 0, 0));
  printf("read-write again: %ld\n", sc(SYS_mprotect, (long)p, 8192 - 100, PROT_READ | PROT_WRITE, 0, 0));
  p[4096] = 7;
  printf("read %d %d\n", p[0], p[4096]);
  printf("none: %ld\n", sc(SYS_mprotect, (long)p + 8192, 4096, PROT_NONE, 0, 0));
  printf("sem: %ld\n", sc(SYS_mprotect, (long)p + 8192, 4096, PROT_READ | 8, 0, 0));
  long text = (long)&main & ~4095L;
  printf("text r-x: %ld\n", sc(SYS_mprotect, text, 4096, PROT_READ | PROT_EXEC, 0, 0));
  printf("munmap: %ld\n", sc(SYS_munmap, (long)p, 3 * 4096, 0, 0, 0));

  /* ppoll */
  int fd = open("f", O_CREAT | O_RDWR, 0644);
  struct pollfd f[6] = {{0, 0, 0x55}, {1, 0, 0x55}, {2, POLLERR | POLLHUP, 0x55}, {-1, POLLIN, 0x55},
                        {fd, POLLIN | POLLOUT | POLLPRI | POLLRDNORM, 0x55}, {99, 0, 0x55}};
  struct timespec ts = {0, 0};
  long r = sc(SYS_ppoll, (long)f, 6, (long)&ts, 0, 8);
  printf("ppoll: %ld", r);
  for (int i = 0; i < 6; i++) printf(" %x", f[i].revents);
  printf("\n");
  struct pollfd g[2] = {{fd, POLLOUT, 0}, {fd, POLLIN, 0}};
  printf("ppoll no timeout: %ld %x %x\n", sc(SYS_ppoll, (long)g, 2, 0, 0, 8), g[0].revents, g[1].revents);
  unsigned long mask = 0;
  printf("ppoll with mask: %ld\n", sc(SYS_ppoll, (long)g, 2, 0, (long)&mask, 8));
  printf("ppoll mask size 4: %ld\n", sc(SYS_ppoll, (long)g, 2, 0, (long)&mask, 4));
  ts.tv_nsec = 1000000000;
  printf("ppoll bad timeout: %ld\n", sc(SYS_ppoll, (long)g, 2, (long)&ts, 0, 8));
  ts.tv_sec = -1; ts.tv_nsec = 0;
  printf("ppoll negative timeout: %ld\n", sc(SYS_ppoll, (long)g, 2, (long)&ts, 0, 8));
  ts.tv_sec = 0;
  printf("ppoll nothing: %ld\n", sc(SYS_ppoll, 0, 0, (long)&ts, 0, 8));

  /* sched_getaffinity */
  unsigned char cpus[128];
  r = sc(SYS_sched_getaffinity, 0, sizeof cpus, (long)cpus, 0, 0);
  printf("affinity: %s\n", r > 0 && r % 8 == 0 && r <= 128 ? "ok" : "bad");
  r = sc(SYS_sched_getaffinity, getpid(), sizeof cpus, (long)cpus, 0, 0);
  printf("affinity of getpid(): %s\n", r > 0 && r % 8 == 0 && r <= 128 ? "ok" : "bad");
  printf("affinity len 7: %ld\n", sc(SYS_sched_getaffinity, 0, 7, (long)cpus, 0, 0));
  printf("affinity len 0: %ld\n", sc(SYS_sched_getaffinity, 0, 0, (long)cpus, 0, 0));
  printf("affinity pid -1: %ld\n", sc(SYS_sched_getaffinity, -1, sizeof cpus, (long)cpus, 0, 0));
  return 0;
}
