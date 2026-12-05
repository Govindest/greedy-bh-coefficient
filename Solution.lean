module

public import Remainder

public section

namespace GreedyBhPalomar
open MathLab.GreedyBh

theorem fixed_order_bound (h : ℕ) (hh : 3 ≤ h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ n ≥ N,
      (greedy h n : ℝ) ≤ (ballotCoefficient h - boxCoefficient h) * (n : ℝ)^degree h
        + K * (n : ℝ)^(degree h - 1) :=
  greedy_bound_with_remainder h hh

#print axioms fixed_order_bound

end GreedyBhPalomar
