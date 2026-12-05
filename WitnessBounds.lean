module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Tactic

@[expose] public section

/-! Kernel checks for the ballot obstruction and the estimates used in the discarded rank box. -/

namespace MathLab.GreedyBh

open Finset
open scoped BigOperators

/-- A sign word with nonnegative prefix sums and final sum one cannot be forward. -/
theorem signed_sum_le_last (a signs : ℕ → ℤ) (m : ℕ) (ha : Monotone a)
    (hprefix : ∀ j < m, 0 ≤ ∑ i ∈ range (j+1), signs i)
    (htotal : ∑ i ∈ range (m+1), signs i = 1) :
    ∑ i ∈ range (m+1), a i * signs i ≤ a m := by
  have heq := Finset.sum_range_by_parts a signs (n := m+1)
  simp only [Nat.add_sub_cancel, smul_eq_mul, htotal, mul_one] at heq
  rw [heq]
  apply sub_le_self
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (sub_nonneg.mpr (ha (Nat.le_succ i))) (hprefix i (mem_range.mp hi))

/-- The uniform powers of two used in the explicit box saving. -/
theorem box_constants (h : ℕ) (hh : 3 ≤ h) :
    h * (h-1) < 2^(2*h-3) ∧ h * (h+1) < 2^(3*h-2) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases hlarge : 3 ≤ h
    · obtain ⟨hfirst,hsecond⟩ := ih hlarge
      have ha : h+1 ≤ 2*(h-1) := by omega
      have hb : h+2 ≤ 2*h := by omega
      have hpow₁ : 2*(h+1)-3 = (2*h-3)+2 := by omega
      have hpow₂ : 3*(h+1)-2 = (3*h-2)+3 := by omega
      constructor
      · rw [hpow₁, pow_add, show (2 : ℕ)^2 = 4 by decide]
        calc
          (h+1)*(h+1-1) = h*(h+1) := by simp [Nat.mul_comm]
          _ ≤ h*(2*(h-1)) := Nat.mul_le_mul_left _ ha
          _ ≤ (h*(h-1))*4 := by rw [← Nat.mul_assoc, Nat.mul_comm h 2, Nat.mul_assoc]; omega
          _ < 2^(2*h-3)*4 := Nat.mul_lt_mul_of_pos_right hfirst (by decide)
      · rw [hpow₂, pow_add, show (2 : ℕ)^3 = 8 by decide]
        calc
          (h+1)*(h+1+1) ≤ (h+1)*(2*h) := Nat.mul_le_mul_left _ hb
          _ ≤ (h*(h+1))*8 := by
            rw [← Nat.mul_assoc, Nat.mul_comm (h+1) 2, Nat.mul_assoc, Nat.mul_comm (h+1) h]
            omega
          _ < 2^(3*h-2)*8 := Nat.mul_lt_mul_of_pos_right hsecond (by decide)
    · have heq : h = 2 := by omega
      subst h
      decide

#print axioms signed_sum_le_last
#print axioms box_constants

end MathLab.GreedyBh
