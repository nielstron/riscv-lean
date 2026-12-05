namespace Benchmark.Task0002

/-- The CRC computed eight bytes at a time. The Linux guard and the timing stage accept this
program (see `README.md`), but its proof is not written: it needs a proof through musl's start-up,
stdio and exit, and a loop invariant relating the two CRC loops. -/
theorem solution : Obligation := by
  sorry

end Benchmark.Task0002
