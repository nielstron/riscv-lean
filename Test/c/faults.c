/* A breakpoint (SIGTRAP) after setting SIGTRAP's action as argv[1] says: "dfl", "ign" (ignored),
   "block" (a handler, but the signal blocked), "handler" (a handler that exits with 7). Linux kills
   the process with SIGTRAP in the first three cases (force_sig_info_to_task) and runs the handler
   in the last. */
#include <signal.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>

struct ksa { unsigned long handler, flags, mask; };

static void handler(int s) {
  (void)s;
  write(1, "caught\n", 7);
  syscall(SYS_exit_group, 7);
}

int main(int argc, char **argv) {
  const char *m = argc > 1 ? argv[1] : "dfl";
  struct ksa a = {0, 0, 0};
  if (!strcmp(m, "ign")) a.handler = 1;
  if (!strcmp(m, "block") || !strcmp(m, "handler")) a.handler = (unsigned long)handler;
  syscall(SYS_rt_sigaction, SIGTRAP, &a, 0, 8);
  if (!strcmp(m, "block")) {
    unsigned long set = 1UL << (SIGTRAP - 1);
    syscall(SYS_rt_sigprocmask, SIG_BLOCK, &set, 0, 8);
  }
  write(1, "before\n", 7);
  __asm__ volatile("ebreak");
  write(1, "after\n", 6);
  return 0;
}
