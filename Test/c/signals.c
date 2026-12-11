/* rt_sigaction, rt_sigprocmask and sigaltstack, called directly (kernel structures, not libc's):
   stored and returned state, the blocked mask's filtering, and the errors. Prints every result.
   The filtering of a new action's flags and mask, where qemu-user deviates from Linux, is in
   sigflags.c. */
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

struct ksa { unsigned long handler, flags, mask; };
struct kss { unsigned long sp; int flags; unsigned long size; };

static long sc(long n, long a, long b, long c, long d) {
  long r = syscall(n, a, b, c, d);
  return r < 0 ? -errno : r;
}

static void handler(int s) { (void)s; }

static void sa(const char *what, int sig, struct ksa *act, int query) {
  struct ksa o;
  memset(&o, 0x5a, sizeof o);
  long r = sc(SYS_rt_sigaction, sig, (long)act, query ? (long)&o : 0, 8);
  if (query && r == 0)
    printf("%s: %ld handler %s flags %lx mask %lx\n", what, r,
           o.handler == (unsigned long)handler ? "h" : o.handler == 0 ? "dfl" : o.handler == 1 ? "ign" : "?",
           o.flags, o.mask);
  else
    printf("%s: %ld\n", what, r);
}

static void ss(const char *what, struct kss *n) {
  struct kss o;
  memset(&o, 0x5a, sizeof o);
  long r = sc(SYS_sigaltstack, (long)n, (long)&o, 0, 0);
  if (r == 0)
    printf("%s: %ld sp %s size %lu flags %d\n", what, r, o.sp == 0 ? "0" : "set", o.size, o.flags);
  else
    printf("%s: %ld\n", what, r);
}

int main(void) {
  struct ksa a;
  /* actions */
  sa("query SIGSEGV", SIGSEGV, 0, 1);
  sa("query SIGKILL", SIGKILL, 0, 1);
  a.handler = (unsigned long)handler;
  a.flags = SA_SIGINFO | SA_ONSTACK | SA_RESTART | SA_NODEFER;
  a.mask = (1UL << (SIGINT - 1)) | (1UL << 40);
  sa("set SIGUSR1", SIGUSR1, &a, 1);
  sa("query SIGUSR1", SIGUSR1, 0, 1);
  a.handler = 1;
  a.flags = 0;
  a.mask = 0;
  sa("ignore SIGUSR1", SIGUSR1, &a, 1);
  sa("query SIGUSR1", SIGUSR1, 0, 1);
  sa("set SIGKILL", SIGKILL, &a, 1);
  sa("set SIGSTOP", SIGSTOP, &a, 0);
  sa("query signal 0", 0, 0, 1);
  sa("query signal 65", 65, 0, 1);
  sa("query signal 64", 64, 0, 1);
  sa("query signal -1", -1, 0, 1);
  printf("sigsetsize 4: %ld\n", sc(SYS_rt_sigaction, SIGUSR1, 0, 0, 4));
  printf("no act, no oact: %ld\n", sc(SYS_rt_sigaction, SIGUSR2, 0, 0, 8));

  /* blocked mask */
  unsigned long set, old;
  set = (1UL << (SIGUSR1 - 1)) | (1UL << (SIGKILL - 1)) | (1UL << (SIGSTOP - 1)) | (1UL << 33);
  old = 0x5a;
  printf("block: %ld old %lx\n", sc(SYS_rt_sigprocmask, SIG_BLOCK, (long)&set, (long)&old, 8), old);
  set = 1UL << (SIGUSR2 - 1);
  printf("block: %ld old %lx\n", sc(SYS_rt_sigprocmask, SIG_BLOCK, (long)&set, (long)&old, 8), old);
  set = 1UL << (SIGUSR1 - 1);
  printf("unblock: %ld old %lx\n", sc(SYS_rt_sigprocmask, SIG_UNBLOCK, (long)&set, (long)&old, 8), old);
  printf("query: %ld old %lx\n", sc(SYS_rt_sigprocmask, SIG_BLOCK, 0, (long)&old, 8), old);
  printf("bad how: %ld\n", sc(SYS_rt_sigprocmask, 7, (long)&set, (long)&old, 8));
  printf("bad how, no set: %ld\n", sc(SYS_rt_sigprocmask, 7, 0, (long)&old, 8));
  printf("bad size: %ld\n", sc(SYS_rt_sigprocmask, SIG_BLOCK, (long)&set, (long)&old, 16));
  set = 1UL << 20;
  printf("setmask: %ld old %lx\n", sc(SYS_rt_sigprocmask, SIG_SETMASK, (long)&set, (long)&old, 8), old);
  printf("query: %ld old %lx\n", sc(SYS_rt_sigprocmask, SIG_SETMASK, 0, (long)&old, 8), old);

  /* alternate stack */
  char *stk = mmap(0, 3 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_STACK, -1, 0);
  if (stk == MAP_FAILED) { printf("mmap failed\n"); return 1; }
  struct kss n;
  ss("query", 0);
  n.sp = (unsigned long)stk; n.flags = 0; n.size = 1024;
  ss("too small", &n);
  n.size = 2047;
  ss("2047", &n);
  n.flags = 5;
  n.size = 8192;
  ss("bad flags", &n);
  n.flags = 0;
  n.size = 2048;
  ss("2048", &n);
  ss("query", 0);
  n.sp = (unsigned long)stk + 4096; n.size = 8192;
  ss("set", &n);
  ss("same again", &n);
  n.flags = SS_ONSTACK;
  ss("onstack mode", &n);
  ss("query", 0);
  n.sp = 12345; n.flags = SS_DISABLE; n.size = 77;
  ss("disable", &n);
  ss("query", 0);
  printf("no arguments: %ld\n", sc(SYS_sigaltstack, 0, 0, 0, 0));
  return 0;
}
