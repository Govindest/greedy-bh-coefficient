module

public import Counts
public import WitnessBounds
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-! Limits of the uniform finite counts, including both rounding cutoffs. -/

namespace MathLab.GreedyBh

open Filter Topology

theorem choose_normalized (k : ℕ) (f : ℕ → ℕ) {b : ℝ}
    (hfinf : Tendsto f atTop atTop)
    (hfrat : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => ((f n).choose k : ℝ) / (n : ℝ)^k)
      atTop (𝓝 (b^k / k.factorial)) := by
  have hinv : Tendsto (fun n : ℕ => (n:ℝ) * (n:ℝ)⁻¹) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)).symm
  have ht := ProbabilityTheory.tendsto_choose_mul_pow_atTop k hinv
  simp only [one_pow] at ht
  have h := (ht.comp hfinf).mul (hfrat.pow k)
  convert h.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [hfinf.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hfn hn
    dsimp [Function.comp_def]
    have hnf : (f n : ℝ) ≠ 0 := by exact_mod_cast (show f n ≠ 0 by omega)
    rw [mul_assoc,← mul_pow,show (f n:ℝ)⁻¹*((f n:ℝ)/n) = (n:ℝ)⁻¹ by field_simp,
      inv_pow,← div_eq_mul_inv]

theorem tendsto_div_nat (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => n / m) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro k
  filter_upwards [eventually_ge_atTop (k*m)] with n hn
  exact (Nat.le_div_iff_mul_le hm).mpr hn

theorem div_ratio (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ((n/m : ℕ) : ℝ) / n) atTop (𝓝 (1 / (m : ℝ))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h := fun _ : ℕ => 1 / (m:ℝ))
      (g := fun n : ℕ => 1/(m:ℝ) - 1/(n:ℝ))
  · simpa using (tendsto_const_nhds (x := 1/(m:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  · exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : 0 < (n:ℝ) := by positivity
    have hmr : 0 < (m:ℝ) := by positivity
    have hp : n ≤ (n/m+1)*m := ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (n/m))).le
    have hpr : (n : ℝ) ≤ (((n/m : ℕ) : ℝ)+1)*m := by exact_mod_cast hp
    have hdiv := (div_le_div_iff₀ hmr hnr).2 (show 1*(n:ℝ) ≤ (((n/m : ℕ):ℝ)+1)*m by simpa)
    rw [add_div] at hdiv
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp := Nat.div_mul_le_self n m
    exact (div_le_div_iff₀ (by positivity : 0 < (n:ℝ)) (by positivity : 0 < (m:ℝ))).2
      (by simpa using (show (((n/m : ℕ):ℝ)*m ≤ n) by exact_mod_cast hp))

theorem tail_ratio :
    Tendsto (fun n : ℕ => ((n-n/2 : ℕ) : ℝ) / n) atTop (𝓝 (1/2 : ℝ)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (div_ratio 2 (by decide))
  have h' : Tendsto (fun n : ℕ => (1:ℝ) - ((n/2 : ℕ):ℝ)/n) atTop (𝓝 (1/2 : ℝ)) := by
    convert h using 1; norm_num
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Nat.cast_sub (by omega : n/2 ≤ n), sub_div, div_self (by positivity : (n:ℝ) ≠ 0)]

theorem tail_atTop : Tendsto (fun n : ℕ => n-n/2) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop (2*b)] with n hn
  omega

theorem normalized_ballot (h : ℕ) (hh : 3 ≤ h) (f : ℕ → ℕ) {b : ℝ}
    (hfinf : Tendsto f atTop atTop)
    (hfrat : Tendsto (fun n : ℕ => (f n:ℝ)/n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (ballotBound h (f n) : ℝ) / (n:ℝ)^(degree h))
      atTop (𝓝 (ballotCoefficient h * b^(degree h))) := by
  have hc : ((degree h).choose (h-2) : ℝ) / (degree h).factorial = ballotCoefficient h := by
    have hle : h-2 ≤ degree h := by unfold degree; omega
    have he := Nat.choose_mul_factorial_mul_factorial hle
    rw [show degree h-(h-2) = h+1 by unfold degree; omega] at he
    have he' : ((degree h).choose (h-2) : ℝ) * ((h-2).factorial : ℝ) *
        ((h+1).factorial : ℝ) = (degree h).factorial := by exact_mod_cast he
    unfold ballotCoefficient
    field_simp
    nlinarith only [he']
  have ht := (choose_normalized (degree h) f hfinf hfrat).const_mul
    (((degree h).choose (h-2) : ℝ))
  have hm : ((degree h).choose (h-2) : ℝ) * (b^(degree h) / (degree h).factorial) =
      ballotCoefficient h*b^(degree h) := by
    rw [← hc]; ring
  rw [hm] at ht
  simpa only [ballotBound,Nat.cast_mul,mul_div_assoc] using ht

theorem normalized_error (h : ℕ) (hh : 3 ≤ h) (f : ℕ → ℕ) {b : ℝ}
    (hfrat : Tendsto (fun n : ℕ => (f n:ℝ)/n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (witnessError h (f n):ℝ)/(n:ℝ)^(degree h)) atTop (𝓝 0) := by
  have h1 := hfrat.add tendsto_one_div_atTop_nhds_zero_nat
  have ht := ((h1.pow (degree h-1)).const_mul ((errorFactor h+1 : ℕ):ℝ)).mul
    tendsto_one_div_atTop_nhds_zero_nat
  simp only [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hd : degree h-1+1=degree h := by unfold degree; omega
  have heq : (n:ℝ)^(degree h) = (n:ℝ)^(degree h-1)*n := by rw [← pow_succ,hd]
  simp only [witnessError,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [← add_div,div_pow,heq]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem normalized_box (h : ℕ) (hh : 3 ≤ h) :
    Tendsto (fun n : ℕ => (excludedBox h n:ℝ)/(n:ℝ)^(degree h)) atTop (𝓝 (boxCoefficient h)) := by
  have h1 := choose_normalized h (fun n => n/4) (tendsto_div_nat 4 (by decide)) (div_ratio 4 (by decide))
  have h2 := choose_normalized (h-1) (fun n => n-n/2) tail_atTop tail_ratio
  have ht := (h1.mul h2).const_mul ((h-1:ℕ):ℝ)
  have hcoef : ((h-1:ℕ):ℝ) * (((1/4 : ℝ)^h / h.factorial) * ((1/2 : ℝ)^(h-1) / (h-1).factorial)) =
      boxCoefficient h := by
    unfold boxCoefficient
    rw [div_mul_div_comm]
  norm_num only [Nat.cast_ofNat] at ht
  rw [hcoef] at ht
  refine ht.congr' ?_
  filter_upwards [] with n
  have hd : h+(h-1)=degree h := by unfold degree; omega
  simp only [excludedBox,Nat.cast_mul]
  rw [← hd,pow_add,div_mul_div_comm,← mul_div_assoc]

#print axioms normalized_ballot
#print axioms normalized_error
#print axioms normalized_box

end MathLab.GreedyBh
