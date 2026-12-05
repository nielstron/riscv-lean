import RISCV.User.Env.PortLemmas

/-!
# Path resolution facts

The steps of the port's path resolution (`alt_rr_fuel`, `Sibyl/Resolve.lean`) that proofs about
programs need most, each as an equation:

* `rr_nil`: no component left: the directory reached;
* `rr_skip`: an empty component (from `a//b`) or `.` stays in the directory;
* `rr_dotdot`, `rr_dotdot_top`: `..` goes to the parent, or stays where there is none (the root);
* `rr_dir`: a component naming a directory enters it;
* `rr_file`, `rr_none`: a last component naming a regular file, or nothing;
* `process_path_name`: a path that is one plain name is resolved from the working directory as the
  one-component list `[n]`; `process_path_file`, `process_path_none`, `process_path_dir` give the
  result for a regular file, a missing name and a directory.

Each step needs search permission on the directory it starts from (`hperm`), as in the port.
-/

namespace RV64.User.Env.Sibyl

theorem lstr_dot : lstr "." = [46] := by decide +kernel
theorem lstr_dotdot : lstr ".." = [46, 46] := by decide +kernel

section
variable {δ φ ι : Type} (ps : rr_params δ φ ι) (fuel k : Nat) (d : δ) (ns : List name)

/-- search permission on `d` -/
abbrev Search (d : δ) : Prop := ps.rr_env.env_prms.cp_has_dir_search_permission ps.rr_s0 d = true

theorem rr_nil : alt_rr_fuel ps (fuel + 1) k d [] = .RR_dir d := rfl

theorem rr_skip {n : name} (hperm : Search ps d) (hn : n = [] ∨ n = lstr ".") :
    alt_rr_fuel ps (fuel + 1) k d (n :: ns) = alt_rr_fuel ps fuel k d ns := by
  rcases hn with rfl | rfl <;> simp [alt_rr_fuel, hperm]

theorem rr_dotdot {p : δ} {x : name} (hperm : Search ps d)
    (hp : ps.rr_env.env_ops.fops_get_parent ps.rr_s0 d = some (p, x)) :
    alt_rr_fuel ps (fuel + 1) k d (lstr ".." :: ns) = alt_rr_fuel ps fuel k p ns := by
  simp [alt_rr_fuel, hperm, rr_dot_dot, hp, lstr_dot, lstr_dotdot]

theorem rr_dotdot_top (hperm : Search ps d) (hp : ps.rr_env.env_ops.fops_get_parent ps.rr_s0 d = none) :
    alt_rr_fuel ps (fuel + 1) k d (lstr ".." :: ns) = alt_rr_fuel ps fuel k d ns := by
  simp [alt_rr_fuel, hperm, rr_dot_dot, hp, lstr_dot, lstr_dotdot]

/-- a name that is not empty, `.` or `..` -/
def Plain (n : name) : Prop := n ≠ [] ∧ n ≠ lstr "." ∧ n ≠ lstr ".."

theorem rr_dir {n : name} {d' : δ} (hperm : Search ps d) (hn : Plain n)
    (hres : ps.rr_env.env_ops.fops_resolve ps.rr_s0 d n = some (.Dir_ref_entry d')) :
    alt_rr_fuel ps (fuel + 1) k d (n :: ns) = alt_rr_fuel ps fuel k d' ns := by
  obtain ⟨h1, h2, h3⟩ := hn
  simp [alt_rr_fuel, hperm, h1, h2, h3, hres]

theorem rr_file {n : name} {i : φ} (hperm : Search ps d) (hn : Plain n)
    (hres : ps.rr_env.env_ops.fops_resolve ps.rr_s0 d n = some (.File_ref_entry i))
    (hreg : (ps.rr_env.env_ops.fops_stat_file ps.rr_s0 i).st_kind ≠ .S_IFLNK) :
    alt_rr_fuel ps (fuel + 1) k d [n] = .RR_file d n i := by
  obtain ⟨h1, h2, h3⟩ := hn
  have hb : ((ps.rr_env.env_ops.fops_stat_file ps.rr_s0 i).st_kind == .S_IFLNK) = false := by
    simpa using hreg
  simp [alt_rr_fuel, hperm, h1, h2, h3, hres, hb]

theorem rr_none {n : name} (hperm : Search ps d) (hn : Plain n)
    (hres : ps.rr_env.env_ops.fops_resolve ps.rr_s0 d n = none) :
    alt_rr_fuel ps (fuel + 1) k d [n] = .RR_none d n := by
  obtain ⟨h1, h2, h3⟩ := hn
  simp [alt_rr_fuel, hperm, h1, h2, h3, hres]

end

/-! ## A path that is one name -/

theorem split_foldl (l : List UInt8) (h : (47 : UInt8) ∉ l) : ∀ (ns : List name) (cur : List UInt8),
    l.foldl (fun (acc : List name × List UInt8) (c : UInt8) =>
      if c = 47 then (acc.1 ++ [acc.2.reverse], []) else (acc.1, c :: acc.2)) (ns, cur) =
      (ns, l.reverse ++ cur) := by
  induction l with
  | nil => intro ns cur; rfl
  | cons c l ih =>
    intro ns cur
    have hc : c ≠ 47 := fun e => h (e ▸ List.mem_cons_self ..)
    have hl : (47 : UInt8) ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.foldl_cons, hc, if_false]
    rw [ih hl]; simp

theorem split_path_plain (n : name) (h : (47 : UInt8) ∉ n) : split_path_string n = .Name_list n [] := by
  unfold split_path_string
  simp only
  rw [split_foldl n h]
  simp [make_ty_name_list]

theorem process_path_name {δ φ ι : Type} (env : environment δ φ ι) (s : ι) (cwd : δ)
    (cmd : ty_os_command) {n : name} (hne : n ≠ []) (h : (47 : UInt8) ∉ n) :
    process_path env s cwd cmd (.CS_Some n) =
      ty_resolve_relative_result2res_name env.env_ops s cwd (.Name_list n [])
        (alt_rr_fuel ⟨env, s, cmd⟩ resolve_fuel 0 cwd [n]) := by
  have hs : nl_starts_with_slash (.Name_list n []) = false := by
    cases n with | nil => exact absurd rfl hne | cons b bs => simp [nl_starts_with_slash]
  simp [process_path, split_path_plain n h, hne, hs, resolve_relative, alt_rr, ty_name_list_to_list]

theorem resolve_fuel_succ : resolve_fuel = (resolve_fuel - 1) + 1 := by decide

/-- a plain name in the working directory that is a regular file -/
theorem process_path_file {δ φ ι : Type} (env : environment δ φ ι) (s : ι) (cwd : δ) (cmd : ty_os_command)
    {n : name} {i : φ} (h : (47 : UInt8) ∉ n) (hn : Plain n)
    (hperm : env.env_prms.cp_has_dir_search_permission s cwd = true)
    (hres : env.env_ops.fops_resolve s cwd n = some (.File_ref_entry i))
    (hreg : (env.env_ops.fops_stat_file s i).st_kind ≠ .S_IFLNK) :
    process_path env s cwd cmd (.CS_Some n) =
      ty_resolve_relative_result2res_name env.env_ops s cwd (.Name_list n []) (.RR_file cwd n i) := by
  rw [process_path_name env s cwd cmd hn.1 h, resolve_fuel_succ]
  rw [rr_file ⟨env, s, cmd⟩ _ _ cwd hperm hn hres hreg]

/-- a plain name in the working directory that does not exist -/
theorem process_path_none {δ φ ι : Type} (env : environment δ φ ι) (s : ι) (cwd : δ) (cmd : ty_os_command)
    {n : name} (h : (47 : UInt8) ∉ n) (hn : Plain n)
    (hperm : env.env_prms.cp_has_dir_search_permission s cwd = true)
    (hres : env.env_ops.fops_resolve s cwd n = none) :
    process_path env s cwd cmd (.CS_Some n) =
      ty_resolve_relative_result2res_name env.env_ops s cwd (.Name_list n []) (.RR_none cwd n) := by
  rw [process_path_name env s cwd cmd hn.1 h, resolve_fuel_succ]
  rw [rr_none ⟨env, s, cmd⟩ _ _ cwd hperm hn hres]

/-- a plain name in the working directory that is a directory -/
theorem process_path_dir {δ φ ι : Type} (env : environment δ φ ι) (s : ι) (cwd : δ) (cmd : ty_os_command)
    {n : name} {d : δ} (h : (47 : UInt8) ∉ n) (hn : Plain n)
    (hperm : env.env_prms.cp_has_dir_search_permission s cwd = true)
    (hres : env.env_ops.fops_resolve s cwd n = some (.Dir_ref_entry d)) :
    process_path env s cwd cmd (.CS_Some n) =
      ty_resolve_relative_result2res_name env.env_ops s cwd (.Name_list n []) (.RR_dir d) := by
  rw [process_path_name env s cwd cmd hn.1 h, resolve_fuel_succ]
  rw [rr_dir ⟨env, s, cmd⟩ _ _ cwd [] hperm hn hres, show resolve_fuel - 1 = (resolve_fuel - 2) + 1 by decide]
  rfl

end RV64.User.Env.Sibyl
