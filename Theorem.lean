module

public import Box
public import Limits

@[expose] public section

/-! Strict improvement of the leading coefficient for every fixed h ≥ 3. -/

namespace MathLab.GreedyBh

open Filter Topology

theorem id_ratio : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (div_self (by positivity : (n:ℝ) ≠ 0)).symm

theorem early_factorial (h : ℕ) (hh : 3 ≤ h) :
    ((h-1).factorial : ℝ) = ((h-1:ℕ):ℝ) * (h-2).factorial := by
  exact_mod_cast (show (h-1).factorial = (h-1)*(h-2).factorial by
    conv_lhs => rw [show h-1 = (h-2)+1 by omega,Nat.factorial_succ]
    congr 1 <;> omega)

theorem box_ratio (h : ℕ) (hh : 3 ≤ h) :
    boxCoefficient h = ballotCoefficient h *
      (h+1 : ℝ) * (1/2 : ℝ)^(3*h-1) := by
  unfold boxCoefficient ballotCoefficient
  have hp : (1/4:ℝ)^h * (1/2:ℝ)^(h-1) = (1/2:ℝ)^(3*h-1) := by
    rw [show (1/4:ℝ) = (1/2)^2 by norm_num,← pow_mul,← pow_add]
    congr 1
    omega
  rw [hp,Nat.factorial_succ (n := h),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [early_factorial h hh]
  have hh1 : (0:ℝ) < (h:ℝ)+1 := by positivity
  have hm : (0:ℝ) < ((h-1:ℕ):ℝ) := by exact_mod_cast (show 0 < h-1 by omega)
  field_simp

theorem low_threshold_lt (h : ℕ) (hh : 3 ≤ h) :
    ballotCoefficient h * (1-(1/2:ℝ)^degree h +
        ((h:ℝ) * ((h-1:ℕ):ℝ))*(1/4:ℝ)^degree h) <
      ballotCoefficient h - boxCoefficient h := by
  let d := degree h
  let s : ℝ := (1/2)^d
  let a : ℝ := (h:ℝ) * ((h-1:ℕ):ℝ)
  have hs : 0 < s := by positivity
  have hC : 0 < ballotCoefficient h := by unfold ballotCoefficient; positivity
  have hpow : (2:ℝ)^(d-2) * s = 1/4 := by
    dsimp [s]
    conv_rhs => rw [show (1/4:ℝ) = (1/2)^2 by norm_num]
    conv_lhs =>
      congr
      · skip
      · rw [show d = (d-2)+2 by dsimp [d,degree]; omega,pow_add]
    rw [← mul_assoc,← mul_pow]
    norm_num
  have ha : a < (2:ℝ)^(d-2) := by
    have hc := (box_constants h hh).1
    rw [show 2*h-3 = d-2 by dsimp [d,degree]; omega] at hc
    unfold a
    exact_mod_cast hc
  have has : a*s < 1/4 := hpow ▸ mul_lt_mul_of_pos_right ha hs
  have hsq : (1/4:ℝ)^d = s*s := by unfold s; rw [← mul_pow]; norm_num
  have hlow : a * (1/4:ℝ)^d < s/4 := by
    rw [hsq,← mul_assoc]
    linarith only [mul_lt_mul_of_pos_right has hs]
  have hbox : boxCoefficient h ≤ ballotCoefficient h * (s/2) := by
    have hbin : ∀ k : ℕ, 3 ≤ k → k+1 ≤ 2^(k-1) := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk
        by_cases hlarge : 3 ≤ k
        · have hb := ih hlarge
          rw [show k+1-1 = (k-1)+1 by omega,pow_succ]
          omega
        · have he : k=2 := by omega
          subst k
          decide
    have hbin' : (h:ℝ)+1 ≤ (2:ℝ)^(h-1) := by exact_mod_cast hbin h hh
    have hone : ((h:ℝ)+1) * (1/2:ℝ)^(h-1) ≤ 1 := by
      calc
        _ ≤ (2:ℝ)^(h-1) * (1/2:ℝ)^(h-1) := mul_le_mul_of_nonneg_right hbin' (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    rw [box_ratio h hh, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [show 3*h-1 = (h-1)+(d+1) by dsimp [d,degree]; omega,pow_add,← mul_assoc]
    calc
      _ ≤ 1*(1/2:ℝ)^(d+1) := mul_le_mul_of_nonneg_right hone (by positivity)
      _ = s/2 := by rw [one_mul,pow_succ]; dsimp [s]; ring
  change ballotCoefficient h * (1-s+a*(1/4:ℝ)^d) < _
  nlinarith only [mul_lt_mul_of_pos_left hlow hC, hbox, mul_pos hC hs]

noncomputable def threshold (h n : ℕ) : ℝ :=
  (ballotBound h n : ℝ) - ballotBound h (n/2) + witnessError h n +
    ((h:ℝ) * ((h-1:ℕ):ℝ)) * ((ballotBound h (n/4):ℝ) + witnessError h (n/4))

theorem finite_improved (h : ℕ) (hh : 3 ≤ h) (n : ℕ) :
    (greedy h n : ℝ) ≤ max (threshold h n)
      ((ballotBound h n : ℝ) + witnessError h n - excludedBox h n) := by
  by_cases hsep : (h-1)*greedy h (n/4) < greedy h (n/2)
  · apply le_max_of_le_right
    have hbox : (greedy h n:ℝ) + excludedBox h n ≤
        (ballotBound h n:ℝ) + witnessError h n := by exact_mod_cast box_bound h hh n hsep
    linarith
  · apply le_max_of_le_left
    have hs : (greedy h (n/2):ℝ) ≤ ((h-1:ℕ):ℝ)*greedy h (n/4) := by
      exact_mod_cast (le_of_not_gt hsep)
    have hq : (greedy h (n/4):ℝ) ≤ (ballotBound h (n/4):ℝ) + witnessError h (n/4) := by
      exact_mod_cast prefix_bound h hh (n/4)
    have hsub := ballot_mono h (show n/2 ≤ n by omega)
    have hv := suffix_bound h hh (show n/2 ≤ n by omega)
    have hv' : (greedy h n:ℝ) ≤ (h:ℝ)*greedy h (n/2) +
        ((ballotBound h n:ℝ) - ballotBound h (n/2)) + witnessError h n := by
      exact_mod_cast (show greedy h n ≤ _ from hv)
    have hmul := mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_left hq (by positivity))) (by positivity : 0 ≤ (h:ℝ))
    unfold threshold
    linarith only [hv', hmul]

theorem improved_coefficient (h : ℕ) (hh : 3 ≤ h) :
    limsup (fun n : ℕ => (greedy h n:ℝ)/(n:ℝ)^degree h) atTop ≤
      ballotCoefficient h - boxCoefficient h := by
  let d := degree h
  let C := ballotCoefficient h
  let D := boxCoefficient h
  let a : ℝ := (h:ℝ) * ((h-1:ℕ):ℝ)
  have hb := normalized_ballot h hh id tendsto_id id_ratio
  simp only [id_eq,one_pow,mul_one] at hb
  have hhalf := normalized_ballot h hh _ (tendsto_div_nat 2 (by decide)) (div_ratio 2 (by decide))
  have hquarter := normalized_ballot h hh _ (tendsto_div_nat 4 (by decide)) (div_ratio 4 (by decide))
  have he := normalized_error h hh id id_ratio
  simp only [id_eq] at he
  have heq := normalized_error h hh _ (div_ratio 4 (by decide))
  have ht₁ := (((hb.sub hhalf).add he).add ((hquarter.add heq).const_mul a))
  have ht₂ := (hb.add he).sub (normalized_box h hh)
  norm_num only [Nat.cast_ofNat, add_zero] at ht₁ ht₂
  have hlim₁ : C-C*(1/2:ℝ)^d+a*(C*(1/4:ℝ)^d) < C-D := by
    have hl := low_threshold_lt h hh
    change C*(1-(1/2:ℝ)^d+a*(1/4:ℝ)^d) < C-D at hl
    linarith only [hl]
  have ht := ht₁.max ht₂
  rw [max_eq_right hlim₁.le] at ht
  refine (limsup_le_limsup ?_ ?_ ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hd : 0 < (n:ℝ)^d := by positivity
    have h := finite_improved h hh n
    have h' := (div_le_div_iff_of_pos_right hd).2 h
    rw [← max_div_div_right hd.le] at h'
    convert h' using 1 <;> simp only [threshold, add_div, sub_div, mul_div_assoc, a, d]
  · exact isCoboundedUnder_le_of_le atTop (fun _ => by positivity)

theorem strict_improvement (h : ℕ) (hh : 3 ≤ h) :
    limsup (fun n : ℕ => (greedy h n:ℝ)/(n:ℝ)^degree h) atTop <
      ballotCoefficient h :=
  (improved_coefficient h hh).trans_lt
    (sub_lt_self _ (by
      have hm : (0:ℝ) < ((h-1:ℕ):ℝ) := by exact_mod_cast (show 0 < h-1 by omega)
      unfold boxCoefficient
      positivity))

theorem ternary_coefficient :
    limsup (fun n : ℕ => (greedy 3 n:ℝ)/(n:ℝ)^5) atTop ≤ (21:ℝ)/512 := by
  have ht := improved_coefficient 3 (by decide)
  norm_num [degree,ballotCoefficient,boxCoefficient,Nat.factorial] at ht ⊢
  convert ht using 1 <;> norm_num

#print axioms finite_improved
#print axioms box_ratio
#print axioms improved_coefficient
#print axioms strict_improvement
#print axioms ternary_coefficient

end MathLab.GreedyBh
