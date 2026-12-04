import RISCV.User.Env.Abi

/-!
# SibylFS's Linux encodings agree with the headers

SibylFS carries its own table of Linux `open` flag values (`linux_int_of_open_flag`, copied by its
authors from glibc's `fcntl.h`). The ABI layer passes the guest's flag word to SibylFS unchanged,
so for every flag the ABI layer accepts, SibylFS's value must be the header value. Checked here at
build time; a different header version that changed a value would fail to compile.
-/

namespace RV64.User.Env
open Sibyl LinuxAbi

private def sibylLinux (f : open_flag) : Nat := ((linux_int_of_open_flag f).map (·.toNat)).getD 0

theorem sibyl_open_flags_match_headers :
    sibylLinux .O_WRONLY = O_WRONLY ∧ sibylLinux .O_RDWR = O_RDWR ∧
    sibylLinux .O_RDONLY = O_RDONLY ∧
    sibylLinux .O_CREAT = O_CREAT ∧ sibylLinux .O_EXCL = O_EXCL ∧
    sibylLinux .O_NOCTTY = O_NOCTTY ∧ sibylLinux .O_TRUNC = O_TRUNC ∧
    sibylLinux .O_APPEND = O_APPEND ∧ sibylLinux .O_NONBLOCK = O_NONBLOCK ∧
    sibylLinux .O_DIRECTORY = O_DIRECTORY ∧ sibylLinux .O_NOFOLLOW = O_NOFOLLOW ∧
    sibylLinux .O_CLOEXEC = O_CLOEXEC ∧ sibylLinux .O_DSYNC = O_DSYNC ∧
    O_ACCMODE = O_WRONLY ||| O_RDWR := by
  decide

/-- Every bit `openFlagsModeled` lets through is one SibylFS decodes. -/
theorem openFlagsModeled_decoded :
    openFlagsModeled = O_WRONLY ||| O_RDWR ||| sibylLinux .O_CREAT ||| sibylLinux .O_EXCL |||
      sibylLinux .O_NOCTTY ||| sibylLinux .O_TRUNC ||| sibylLinux .O_APPEND |||
      sibylLinux .O_NONBLOCK ||| sibylLinux .O_DIRECTORY ||| sibylLinux .O_NOFOLLOW |||
      sibylLinux .O_CLOEXEC := by
  decide

/-- Every SibylFS error except `EUNKNOWNERR` has a Linux errno. -/
theorem errnoOf_total : ∀ e : error, (∀ n, e ≠ .EUNKNOWNERR n) → (errnoOf e).isSome := by
  intro e h; cases e <;> first | rfl | exact absurd rfl (h _)

end RV64.User.Env
