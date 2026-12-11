/*
 * Probe for the Linux riscv64 system-call ABI. Compiled (never run) for riscv64 against the pinned
 * kernel headers; every SYM line becomes a marker in the generated assembly, from which
 * gen_abi.py writes RISCV/User/Env/LinuxAbi.lean. This is the technique of the kernel's own
 * asm-offsets.c. Nothing here is a value: only names, resolved by the headers and the compiler.
 */
#include <asm/unistd.h>
#include <asm/errno.h>
#include <asm/stat.h>
#include <asm/ioctls.h>
#include <asm/mman.h>
#include <linux/mman.h>
#include <linux/fcntl.h>
#include <linux/stat.h>
#include <linux/fs.h>
#include <linux/uio.h>
#include <linux/limits.h>
#include <linux/resource.h>
#include <asm/signal.h>
#include <linux/elf.h>
#include <linux/auxvec.h>
#include <asm/hwcap.h>
#include <linux/signal.h>
#include <asm/poll.h>
#include <linux/time_types.h>
#include <asm/sigcontext.h>
#include <asm/ucontext.h>
#include <asm/siginfo.h>

/* the kernel's struct sigaction is the UAPI one when the architecture has no SA_RESTORER
   (include/linux/signal_types.h); riscv has none */
#ifdef SA_RESTORER
#error "SA_RESTORER: the kernel's struct sigaction has an sa_restorer field"
#endif

/* arch/riscv/kernel/signal.c: the signal frame (CONFIG_MMU), whose size without vector state
   bounds the size of an alternate signal stack (sigaltstack_size_valid) */
struct rt_sigframe { struct siginfo info; struct ucontext uc; };

/* include/linux/dirent.h and include/linux/fs_types.h are kernel-internal (not UAPI); they are
   included from the pinned kernel source with the kernel's type names. */
typedef __u64 u64;
typedef __s64 s64;
#include "linux/dirent.h"
#define S_DT_SHIFT 12
#include "fs_types_dt.h"

#define SYM(name, val) __asm__ volatile("\n# @@ABI " #name " %0" : : "i"((long)(val)))
#define OFF(s, f) SYM(s##_##f##_off, __builtin_offsetof(struct s, f)); \
                  SYM(s##_##f##_size, sizeof(((struct s *)0)->f))

void probe(void) {
  /* system-call numbers */
  SYM(SYS_openat, __NR_openat); SYM(SYS_close, __NR_close); SYM(SYS_read, __NR_read);
  SYM(SYS_write, __NR_write); SYM(SYS_readv, __NR_readv); SYM(SYS_writev, __NR_writev);
  SYM(SYS_pread64, __NR_pread64); SYM(SYS_pwrite64, __NR_pwrite64); SYM(SYS_lseek, __NR_lseek);
  SYM(SYS_getdents64, __NR_getdents64); SYM(SYS_mkdirat, __NR_mkdirat);
  SYM(SYS_unlinkat, __NR_unlinkat); SYM(SYS_renameat2, __NR_renameat2); SYM(SYS_linkat, __NR_linkat);
  SYM(SYS_symlinkat, __NR_symlinkat); SYM(SYS_readlinkat, __NR_readlinkat);
  SYM(SYS_newfstatat, __NR_newfstatat); SYM(SYS_fstat, __NR_fstat); SYM(SYS_truncate, __NR_truncate);
  SYM(SYS_chdir, __NR_chdir); SYM(SYS_fchmodat, __NR_fchmodat); SYM(SYS_umask, __NR_umask);
  SYM(SYS_ioctl, __NR_ioctl); SYM(SYS_brk, __NR_brk); SYM(SYS_mmap, __NR_mmap);
  SYM(SYS_munmap, __NR_munmap); SYM(SYS_set_tid_address, __NR_set_tid_address);
  SYM(SYS_fcntl, __NR_fcntl);
  SYM(SYS_getpid, __NR_getpid); SYM(SYS_gettid, __NR_gettid); SYM(SYS_exit, __NR_exit); SYM(SYS_exit_group, __NR_exit_group);
#ifdef __NR_renameat
  SYM(SYS_renameat, __NR_renameat);
#endif
#ifdef __NR_open
  SYM(SYS_open, __NR_open);
#endif

  /* open(2) flags, *at flags */
  SYM(O_ACCMODE, O_ACCMODE); SYM(O_RDONLY, O_RDONLY); SYM(O_WRONLY, O_WRONLY); SYM(O_RDWR, O_RDWR);
  SYM(O_CREAT, O_CREAT); SYM(O_EXCL, O_EXCL); SYM(O_NOCTTY, O_NOCTTY); SYM(O_TRUNC, O_TRUNC);
  SYM(O_APPEND, O_APPEND); SYM(O_NONBLOCK, O_NONBLOCK); SYM(O_DSYNC, O_DSYNC);
  SYM(O_DIRECTORY, O_DIRECTORY); SYM(O_NOFOLLOW, O_NOFOLLOW); SYM(O_CLOEXEC, O_CLOEXEC);
  SYM(O_LARGEFILE, O_LARGEFILE); SYM(O_SYNC, O_SYNC); SYM(O_PATH, O_PATH); SYM(O_TMPFILE, O_TMPFILE);
  SYM(O_NOATIME, O_NOATIME); SYM(FASYNC, FASYNC); SYM(O_DIRECT, O_DIRECT);
  SYM(AT_FDCWD, AT_FDCWD); SYM(AT_SYMLINK_NOFOLLOW, AT_SYMLINK_NOFOLLOW);
  SYM(AT_REMOVEDIR, AT_REMOVEDIR); SYM(AT_SYMLINK_FOLLOW, AT_SYMLINK_FOLLOW);
  SYM(AT_EMPTY_PATH, AT_EMPTY_PATH);
  SYM(F_DUPFD, F_DUPFD); SYM(F_GETFD, F_GETFD); SYM(F_SETFD, F_SETFD); SYM(F_GETFL, F_GETFL);
  SYM(F_SETFL, F_SETFL); SYM(FD_CLOEXEC, FD_CLOEXEC); SYM(O_NDELAY, O_NDELAY);
  SYM(SEEK_SET, SEEK_SET); SYM(SEEK_CUR, SEEK_CUR); SYM(SEEK_END, SEEK_END);
  SYM(SEEK_DATA, SEEK_DATA); SYM(SEEK_HOLE, SEEK_HOLE);

  /* memory, ioctl, limits */
  SYM(PROT_READ, PROT_READ); SYM(PROT_WRITE, PROT_WRITE); SYM(PROT_EXEC, PROT_EXEC);
  SYM(MAP_PRIVATE, MAP_PRIVATE); SYM(MAP_ANONYMOUS, MAP_ANONYMOUS); SYM(MAP_FIXED, MAP_FIXED);
  SYM(TIOCGWINSZ, TIOCGWINSZ); SYM(UIO_MAXIOV, UIO_MAXIOV); SYM(PATH_MAX, PATH_MAX);
  SYM(NAME_MAX, NAME_MAX);
  SYM(ARG_MAX, ARG_MAX); SYM(_STK_LIM, _STK_LIM);

  /* signals */
  SYM(SIGILL, SIGILL); SYM(SIGTRAP, SIGTRAP); SYM(SIGBUS, SIGBUS); SYM(SIGSEGV, SIGSEGV);

  /* errno */
  SYM(EPERM, EPERM); SYM(ENOENT, ENOENT); SYM(ESRCH, ESRCH); SYM(EINTR, EINTR); SYM(EIO, EIO);
  SYM(ENXIO, ENXIO); SYM(E2BIG, E2BIG); SYM(ENOEXEC, ENOEXEC); SYM(EBADF, EBADF);
  SYM(ECHILD, ECHILD); SYM(EAGAIN, EAGAIN); SYM(EWOULDBLOCK, EWOULDBLOCK); SYM(ENOMEM, ENOMEM);
  SYM(EACCES, EACCES); SYM(EFAULT, EFAULT); SYM(EBUSY, EBUSY); SYM(EEXIST, EEXIST);
  SYM(EXDEV, EXDEV); SYM(ENODEV, ENODEV); SYM(ENOTDIR, ENOTDIR); SYM(EISDIR, EISDIR);
  SYM(EINVAL, EINVAL); SYM(ENFILE, ENFILE); SYM(EMFILE, EMFILE); SYM(ENOTTY, ENOTTY);
  SYM(EFBIG, EFBIG); SYM(ENOSPC, ENOSPC); SYM(ESPIPE, ESPIPE); SYM(EROFS, EROFS);
  SYM(EMLINK, EMLINK); SYM(EPIPE, EPIPE); SYM(EDOM, EDOM); SYM(ERANGE, ERANGE);
  SYM(EDEADLK, EDEADLK); SYM(ENAMETOOLONG, ENAMETOOLONG); SYM(ENOLCK, ENOLCK);
  SYM(ENOSYS, ENOSYS); SYM(ENOTEMPTY, ENOTEMPTY); SYM(ELOOP, ELOOP); SYM(EOVERFLOW, EOVERFLOW);
  SYM(ENOTSOCK, ENOTSOCK); SYM(EDESTADDRREQ, EDESTADDRREQ); SYM(EMSGSIZE, EMSGSIZE);
  SYM(EPROTOTYPE, EPROTOTYPE); SYM(ENOPROTOOPT, ENOPROTOOPT); SYM(EPROTONOSUPPORT, EPROTONOSUPPORT);
  SYM(ESOCKTNOSUPPORT, ESOCKTNOSUPPORT); SYM(EOPNOTSUPP, EOPNOTSUPP); SYM(EPFNOSUPPORT, EPFNOSUPPORT);
  SYM(EAFNOSUPPORT, EAFNOSUPPORT); SYM(EADDRINUSE, EADDRINUSE); SYM(EADDRNOTAVAIL, EADDRNOTAVAIL);
  SYM(ENETDOWN, ENETDOWN); SYM(ENETUNREACH, ENETUNREACH); SYM(ENETRESET, ENETRESET);
  SYM(ECONNABORTED, ECONNABORTED); SYM(ECONNRESET, ECONNRESET); SYM(ENOBUFS, ENOBUFS);
  SYM(EISCONN, EISCONN); SYM(ENOTCONN, ENOTCONN); SYM(ESHUTDOWN, ESHUTDOWN);
  SYM(ETOOMANYREFS, ETOOMANYREFS); SYM(ETIMEDOUT, ETIMEDOUT); SYM(ECONNREFUSED, ECONNREFUSED);
  SYM(EHOSTDOWN, EHOSTDOWN); SYM(EHOSTUNREACH, EHOSTUNREACH); SYM(EALREADY, EALREADY);
  SYM(EINPROGRESS, EINPROGRESS);

  /* file types */
  SYM(S_IFMT, S_IFMT); SYM(S_IFREG, S_IFREG); SYM(S_IFDIR, S_IFDIR); SYM(S_IFLNK, S_IFLNK);
  SYM(S_IFIFO, S_IFIFO); SYM(S_IFCHR, S_IFCHR); SYM(S_IFBLK, S_IFBLK); SYM(S_IFSOCK, S_IFSOCK);
  SYM(DT_UNKNOWN, DT_UNKNOWN); SYM(DT_FIFO, DT_FIFO); SYM(DT_CHR, DT_CHR); SYM(DT_DIR, DT_DIR);
  SYM(DT_BLK, DT_BLK); SYM(DT_REG, DT_REG); SYM(DT_LNK, DT_LNK); SYM(DT_SOCK, DT_SOCK);

  /* struct stat (asm-generic) */
  SYM(stat_size, sizeof(struct stat));
  OFF(stat, st_dev); OFF(stat, st_ino); OFF(stat, st_mode); OFF(stat, st_nlink); OFF(stat, st_uid);
  OFF(stat, st_gid); OFF(stat, st_rdev); OFF(stat, st_size); OFF(stat, st_blksize);
  OFF(stat, st_blocks); OFF(stat, st_atime); OFF(stat, st_atime_nsec); OFF(stat, st_mtime);
  OFF(stat, st_mtime_nsec); OFF(stat, st_ctime); OFF(stat, st_ctime_nsec);

  /* ELF executables (linux/elf.h, linux/elf-em.h) and the initial stack (linux/auxvec.h) */
  SYM(ELFCLASS64, ELFCLASS64); SYM(ELFDATA2LSB, ELFDATA2LSB); SYM(EV_CURRENT, EV_CURRENT);
  SYM(EI_CLASS, EI_CLASS); SYM(EI_DATA, EI_DATA); SYM(EI_VERSION, EI_VERSION);
  SYM(ET_EXEC, ET_EXEC); SYM(ET_DYN, ET_DYN); SYM(EM_RISCV, EM_RISCV);
  SYM(PT_LOAD, PT_LOAD); SYM(PT_INTERP, PT_INTERP); SYM(PT_TLS, PT_TLS); SYM(PT_PHDR, PT_PHDR);
  SYM(PT_GNU_STACK, PT_GNU_STACK);
  SYM(PF_R, PF_R); SYM(PF_W, PF_W); SYM(PF_X, PF_X);
  SYM(elf64_hdr_size, sizeof(struct elf64_hdr));
  OFF(elf64_hdr, e_ident); OFF(elf64_hdr, e_type); OFF(elf64_hdr, e_machine);
  OFF(elf64_hdr, e_version); OFF(elf64_hdr, e_entry); OFF(elf64_hdr, e_phoff);
  OFF(elf64_hdr, e_phentsize); OFF(elf64_hdr, e_phnum);
  SYM(elf64_phdr_size, sizeof(struct elf64_phdr));
  OFF(elf64_phdr, p_type); OFF(elf64_phdr, p_flags); OFF(elf64_phdr, p_offset);
  OFF(elf64_phdr, p_vaddr); OFF(elf64_phdr, p_filesz); OFF(elf64_phdr, p_memsz);
  SYM(AT_NULL, AT_NULL); SYM(AT_PHDR, AT_PHDR); SYM(AT_PHENT, AT_PHENT); SYM(AT_PHNUM, AT_PHNUM);
  SYM(AT_PAGESZ, AT_PAGESZ); SYM(AT_ENTRY, AT_ENTRY); SYM(AT_UID, AT_UID); SYM(AT_EUID, AT_EUID);
  SYM(AT_GID, AT_GID); SYM(AT_EGID, AT_EGID); SYM(AT_HWCAP, AT_HWCAP); SYM(AT_CLKTCK, AT_CLKTCK);
  SYM(AT_SECURE, AT_SECURE); SYM(AT_RANDOM, AT_RANDOM);
  SYM(COMPAT_HWCAP_ISA_I, COMPAT_HWCAP_ISA_I); SYM(COMPAT_HWCAP_ISA_M, COMPAT_HWCAP_ISA_M);
  SYM(COMPAT_HWCAP_ISA_A, COMPAT_HWCAP_ISA_A); SYM(COMPAT_HWCAP_ISA_F, COMPAT_HWCAP_ISA_F);
  SYM(COMPAT_HWCAP_ISA_D, COMPAT_HWCAP_ISA_D); SYM(COMPAT_HWCAP_ISA_C, COMPAT_HWCAP_ISA_C);

  /* struct linux_dirent64; records are aligned to sizeof(u64) (fs/readdir.c, filldir64) */
  OFF(linux_dirent64, d_ino); OFF(linux_dirent64, d_off); OFF(linux_dirent64, d_reclen);
  OFF(linux_dirent64, d_type);
  SYM(linux_dirent64_d_name_off, __builtin_offsetof(struct linux_dirent64, d_name));
  SYM(dirent_align, sizeof(u64));

  /* signals, polling, CPU affinity, memory protection (the system calls of a Rust std start-up) */
  SYM(SYS_ppoll, __NR_ppoll); SYM(SYS_rt_sigaction, __NR_rt_sigaction);
  SYM(SYS_rt_sigprocmask, __NR_rt_sigprocmask); SYM(SYS_sigaltstack, __NR_sigaltstack);
  SYM(SYS_mprotect, __NR_mprotect); SYM(SYS_sched_getaffinity, __NR_sched_getaffinity);
  SYM(PROT_NONE, PROT_NONE); SYM(PROT_SEM, PROT_SEM); SYM(PROT_GROWSDOWN, PROT_GROWSDOWN);
  SYM(PROT_GROWSUP, PROT_GROWSUP); SYM(MAP_STACK, MAP_STACK);
  SYM(POLLIN, POLLIN); SYM(POLLPRI, POLLPRI); SYM(POLLOUT, POLLOUT); SYM(POLLERR, POLLERR);
  SYM(POLLHUP, POLLHUP); SYM(POLLNVAL, POLLNVAL); SYM(POLLRDNORM, POLLRDNORM);
  SYM(POLLRDBAND, POLLRDBAND); SYM(POLLWRNORM, POLLWRNORM); SYM(POLLWRBAND, POLLWRBAND);
  SYM(pollfd_size, sizeof(struct pollfd));
  OFF(pollfd, fd); OFF(pollfd, events); OFF(pollfd, revents);
  SYM(__kernel_timespec_size, sizeof(struct __kernel_timespec));
  OFF(__kernel_timespec, tv_sec); OFF(__kernel_timespec, tv_nsec);
  SYM(INR_OPEN_CUR, INR_OPEN_CUR);
  SYM(SIGKILL, SIGKILL); SYM(SIGSTOP, SIGSTOP); SYM(_NSIG, _NSIG);
  SYM(SIG_BLOCK, SIG_BLOCK); SYM(SIG_UNBLOCK, SIG_UNBLOCK); SYM(SIG_SETMASK, SIG_SETMASK);
  SYM(SIG_DFL, SIG_DFL); SYM(SIG_IGN, SIG_IGN);
  SYM(SA_NOCLDSTOP, SA_NOCLDSTOP); SYM(SA_NOCLDWAIT, SA_NOCLDWAIT); SYM(SA_SIGINFO, SA_SIGINFO);
  SYM(SA_ONSTACK, SA_ONSTACK); SYM(SA_RESTART, SA_RESTART); SYM(SA_NODEFER, SA_NODEFER);
  SYM(SA_RESETHAND, SA_RESETHAND); SYM(SA_EXPOSE_TAGBITS, SA_EXPOSE_TAGBITS);
  SYM(SA_UNSUPPORTED, SA_UNSUPPORTED);
  SYM(sigset_t_size, sizeof(sigset_t));
  SYM(sigaction_size, sizeof(struct sigaction));
  OFF(sigaction, sa_handler); OFF(sigaction, sa_flags); OFF(sigaction, sa_mask);
  SYM(SS_ONSTACK, SS_ONSTACK); SYM(SS_DISABLE, SS_DISABLE); SYM(SS_AUTODISARM, SS_AUTODISARM);
  SYM(MINSIGSTKSZ, MINSIGSTKSZ);
  SYM(stack_t_size, sizeof(stack_t));
  OFF(sigaltstack, ss_sp); OFF(sigaltstack, ss_flags); OFF(sigaltstack, ss_size);
  SYM(rt_sigframe_size, sizeof(struct rt_sigframe));
}
