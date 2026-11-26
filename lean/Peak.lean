import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace Ranking.Peak

/-- The deterministic part of Corollary 6.10. One uniform error bound is
needed on the whole interval. This lemma does not assert that estimate. -/
theorem no_return_of_deep_drop (k i : ℕ) (R f : ℕ → ℝ) (E : ℝ)
    (hk : |Real.log (R k)-f k| ≤ E) (hi : |Real.log (R i)-f i| ≤ E)
    (htrend : f i ≤ f k) (rk : 0 < R k) (ri : 0 < R i)
    (drop : R k < Real.exp (-2*E)) : R i < 1 := by
  have a := (abs_le.mp hk).1
  have b := (abs_le.mp hi).2
  have c := Real.log_lt_log rk drop
  rw [Real.log_exp] at c
  apply (Real.log_lt_log_iff ri zero_lt_one).mp
  rw [Real.log_one]
  linarith

#print axioms no_return_of_deep_drop
end Ranking.Peak
