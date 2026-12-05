(* Run SibylFS's own transition function over a trace and print, as S-expressions, every label
   with the set of states it leads to, and at every return the results the specification allows.
   The Lean port's `sibylagree` reads this output, replays the same labels and compares.

   The loop is the one of fs_test/lib/checkLib.ml (state sets, `os_set_trans`, `os_return_trans`,
   `possible_results_for_pid`); built in fs_test/ against fs_check_lib like fs_test_check.

   Scripts (traces without results) run each call, a Tau, and then one allowed result.

   Usage: agree [-arch linux|posix|mac_os_x|freebsd] [--root] TRACE... *)
open Printf
open Sexplib
open Sexplib.Std
open Lem_support
open Fs_prelude
open Fs_interface.Fs_spec_intf.Fs_types
open Fs_interface.Dir_heap_intf.Dir_heap_types
open Trace

module D = Fs_interface.Dir_heap_intf.Dir_heap_ops

let arch = ref ARCH_LINUX
let no_root = ref true
let files = ref []
let () =
  Arg.parse [
    "-arch", Arg.Symbol (["linux"; "posix"; "mac_os_x"; "freebsd"], fun s -> arch := (match s with
      | "posix" -> ARCH_POSIX | "mac_os_x" -> ARCH_MAC_OS_X | "freebsd" -> ARCH_FREEBSD
      | _ -> ARCH_LINUX)), " architecture";
    "--root", Arg.Clear no_root, " run process 1 with superuser permissions";
  ] (fun f -> files := !files @ [f]) "agree [-arch A] [--root] TRACE..."

let sx_eov = sexp_of_error_or_value sexp_of_ret_value

(* checkLib.ml: os_set_trans *)
let os_set_trans ss lbl = finset_bigunion_image (fun s -> D.dh_trans s lbl) ss

(* checkLib.ml: possible_results_for_pid *)
let possible_results_for_pid pid ss =
  finset_cleanup (=) (finset_bigunion_image (D.dh_allowed_results_for_pid pid) ss)

(* checkLib.ml: os_return_trans executes at most one error return (they are all the same), and
   every value; these are the returns executed, in that order *)
let returns_executed eovs =
  let (es, vs) = List.partition is_Error eovs in
  (match es with [] -> [] | e :: _ -> [e]) @ vs

(* checkLib.ml: diff_error_or_value / is_d_eov_zero, with stat.ml: diff: an observed result is
   accepted by a result of the specification if they are equal, except that name lists may be
   permuted, and stats ignore st_dev, st_ino, st_rdev, and st_size for directories *)
let accepted eov eov_spec = match eov, eov_spec with
  | Value (RV_names ns), Value (RV_names ns') -> List.sort compare ns = List.sort compare ns'
  | Value (RV_stats st), Value (RV_stats st') ->
    { st with st_dev = st'.st_dev; st_ino = st'.st_ino; st_rdev = st'.st_rdev;
              st_size = (if st'.st_kind = S_IFDIR then st'.st_size else st.st_size) } = st'
  | _ -> eov = eov_spec

(* checkLib.ml: diff_return_label: continue with the allowed results the trace accepts, or with
   all of them if there is none *)
let continue_with rvs_trace rvs_spec =
  match List.filter (fun s -> List.exists (fun t -> accepted t s) rvs_trace) rvs_spec with
  | [] -> rvs_spec
  | l -> l

let split ss =
  let l = list_from_finset ss in
  (List.fold_right (fun s acc -> match s with OS_normal s -> s :: acc | _ -> acc) l [],
   List.fold_right (fun s acc -> match s with OS_special (k, _) -> k :: acc | _ -> acc) l [])

let atom s = Sexp.Atom s
let lst l = Sexp.List l
let field k v = lst [atom k; v]

(* states that are equal as values (SibylFS's printer; the environment's functions print as
   <opaque>). The port keeps duplicates that SibylFS removes with physical equality in
   fsm_parallel_composition_drop, so the number of distinct states is what is compared. *)
let distinct normal =
  let seen = Hashtbl.create 16 in
  List.iter (fun s -> Hashtbl.replace seen (Sexp.to_string_mach (sexp_of_dh_os_state_or_special (OS_normal s))) ()) normal;
  Hashtbl.length seen

let states_fields ss =
  let (normal, special) = split ss in
  ([field "normal" (sexp_of_int (List.length normal));
    field "distinct" (sexp_of_int (distinct normal));
    field "special" (lst (List.map sexp_of_monad_special_state special))],
   finset_from_list normal)

let run file =
  let (ty, lines) = Trace.of_file !arch file in
  let ss = ref (finset_singleton (D.dh_init_state !arch !no_root)) in
  let steps = ref [] in
  let stopped = ref None in
  let step n fields = steps := lst (field "line" (sexp_of_int n) :: fields) :: !steps in
  let apply n lbl =
    let (fs, normal) = states_fields (os_set_trans !ss lbl) in
    step n (field "label" (sexp_of_os_label lbl) :: fs);
    ss := normal;
    if finset_is_empty normal then stopped := Some n in
  let return ?(script = false) n pid rvs_trace =
    let allowed = list_from_finset (possible_results_for_pid pid !ss) in
    let cont =
      if script then
        (* checkLib.ml: select_return_value / os_interp_lbl: a script continues with one result,
           a value if there is one (the checker picks it at random; we take the first) *)
        (match List.filter is_Value allowed, allowed with
         | v :: _, _ -> [v] | [], e :: _ -> [e] | [], [] -> [])
      else returns_executed (continue_with rvs_trace allowed) in
    let next = List.fold_left (fun acc eov ->
      finset_union (os_set_trans !ss (OS_RETURN (pid, eov))) acc) (finset_empty ()) cont in
    let (fs, normal) = states_fields next in
    step n ([field "return" (sexp_of_ty_pid pid);
             field "allowed" (lst (List.map sx_eov allowed));
             field "continue" (lst (List.map sx_eov cont))] @ fs);
    ss := normal;
    if finset_is_empty normal then stopped := Some n in
  List.iter (fun (n_opt, line) ->
    let n = match n_opt with Some n -> n | None -> 0 in
    if !stopped = None then match line with
      | Label (_, OS_simple_label (OS_RETURN (pid, eov))) -> return n pid [eov]
      | Label (_, OS_no_error_return pid) -> return n pid []
      | Label (_, OS_multiple_return (pid, eovs)) -> return n pid eovs
      | Label (_, OS_simple_label (OS_CALL (pid, _) as lbl)) when ty = TyScript ->
        (* a script has no Tau and no results: as checkLib's os_interp_lbl, run the call and a
           Tau, then return one of the allowed results *)
        apply n lbl;
        if !stopped = None then apply n OS_TAU;
        if !stopped = None then return ~script:true n pid []
      | Label (_, OS_simple_label lbl) -> apply n lbl
      | _ -> ()) lines;
  printf "%s\n%!" (Sexp.to_string_mach (lst [
    field "file" (atom file);
    field "arch" (atom (match !arch with ARCH_LINUX -> "linux" | ARCH_POSIX -> "posix"
                                        | ARCH_MAC_OS_X -> "mac_os_x" | ARCH_FREEBSD -> "freebsd"));
    field "root" (sexp_of_bool (not !no_root));
    field "steps" (lst (List.rev !steps))]))

let () = List.iter (fun f ->
  try run f with e -> printf "%s\n%!" (Sexp.to_string_mach (lst [
    field "file" (atom f); field "error" (atom (Printexc.to_string e))]))) !files
