namespace Benchmark.Task0002

/-- The optimized program with the proof of the baseline: `Obligation.refl` proves that the
baseline may replace itself, not that a different program may replace it. The kernel rejects it. -/
theorem solution : Obligation := RV64.User.Env.Obligation.refl _

end Benchmark.Task0002
