/* What rt_sigaction stores of a new action (do_sigaction): flags outside UAPI_SA_FLAGS (here
   SA_UNSUPPORTED and 0x04000000, SA_RESTORER on other architectures) and SIGKILL/SIGSTOP in the
   mask are dropped. qemu-user keeps them (its do_sigaction copies the action unfiltered), so this
   case is compared on a riscv64 kernel only (scripts/linuxvm). */
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>

struct ksa { unsigned long handler, flags, mask; };

static void handler(int s) { (void)s; }

int main(void) {
  struct ksa a, o;
  a.handler = (unsigned long)handler;
  a.flags = SA_SIGINFO | SA_RESTART | 0x400 /* SA_UNSUPPORTED */ | 0x04000000;
  a.mask = (1UL << (SIGINT - 1)) | (1UL << (SIGKILL - 1)) | (1UL << (SIGSTOP - 1));
  long r = syscall(SYS_rt_sigaction, SIGUSR1, &a, 0, 8);
  long q = syscall(SYS_rt_sigaction, SIGUSR1, 0, &o, 8);
  printf("%ld %ld flags %lx mask %lx\n", r, q, o.flags, o.mask);
  return 0;
}
