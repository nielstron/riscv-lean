import RelDefs

/-!
# Simulation

`ends_iff`: if a relation between configurations always lets the two runs either end at once with
the same world and finish, or take some positive numbers of steps (not necessarily equal) to
related configurations, then related configurations have the same observations, on every choice
stream. The proof is by induction on the fuel of the finished run, in either direction.
-/

namespace RV64.User.Env.Rel

open RV64.User RV64.User.Env

/-- one round of the simulation -/
def SimStep (c : Choices) (R : Cfg → Cfg → Prop) (σ σ' : Cfg) : Prop :=
  (∃ w f, Done c σ w f ∧ Done c σ' w f) ∨
    (∃ k k' τ τ', 0 < k ∧ 0 < k' ∧ Steps c σ k τ ∧ Steps c σ' k' τ' ∧ R τ τ')

theorem ends_of_sim {c : Choices} (R : Cfg → Cfg → Prop) (h : ∀ σ σ', R σ σ' → SimStep c R σ σ') :
    ∀ n σ σ' o, R σ σ' → Observe (σ.run c n) = some o → Ends c σ' o := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro σ σ' o hR ho
    rcases h σ σ' hR with ⟨w, f, ⟨why, hd⟩, ⟨why', hd'⟩⟩ | ⟨k, k', τ, τ', hk, hk', hs, hs', hR'⟩
    · cases n with
      | zero => simp [Cfg.run, runIO, Observe] at ho
      | succ m =>
        rw [hd m] at ho
        refine ⟨1, ?_⟩
        rw [show (1 : Nat) = 0 + 1 from rfl, hd' 0]
        simpa [Observe] using ho
    · by_cases hn : n < k
      · rw [hs.short n hn] at ho; simp [Observe] at ho
      · have e : n = (n - k) + k := by omega
        rw [e, hs.run] at ho
        obtain ⟨m', hm'⟩ := ih (n - k) (by omega) τ τ' o hR' ho
        exact ⟨m' + k', by rw [hs'.run]; exact hm'⟩

/-- Related configurations have the same observations. -/
theorem ends_iff {c : Choices} (R : Cfg → Cfg → Prop) (h : ∀ σ σ', R σ σ' → SimStep c R σ σ')
    {σ σ' : Cfg} (hR : R σ σ') (o : Observation) : Ends c σ o ↔ Ends c σ' o := by
  constructor
  · rintro ⟨n, hn⟩; exact ends_of_sim R h n σ σ' o hR hn
  · rintro ⟨n, hn⟩
    refine ends_of_sim (fun a b => R b a) ?_ n σ' σ o hR hn
    intro a b hab
    rcases h b a hab with ⟨w, f, h1, h2⟩ | ⟨k, k', τ, τ', hk, hk', hs, hs', hR'⟩
    · exact Or.inl ⟨w, f, h2, h1⟩
    · exact Or.inr ⟨k', k, τ', τ, hk', hk, hs', hs, hR'⟩

end RV64.User.Env.Rel
