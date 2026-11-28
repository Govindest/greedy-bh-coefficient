import Theorem

/-! The finite covering estimate gives a full power-saving remainder. -/

namespace MathLab.GreedyBh

open Filter Asymptotics Finset
open scoped BigOperators

private def power (k : ℕ) (n : ℕ) : ℝ := (n:ℝ)^k

/-- The error after taking out a specified leading monomial. -/
private def HasRemainder (f : ℕ → ℝ) (c : ℝ) (k : ℕ) : Prop :=
  (fun n => f n - c * power k n) =O[atTop] power (k-1)

private theorem power_order {a b : ℕ} (hab : a ≤ b) : power a =O[atTop] power b := by
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [one_mul,Real.norm_of_nonneg (show 0 ≤ power a n by unfold power; positivity),
    Real.norm_of_nonneg (show 0 ≤ power b n by unfold power; positivity)]
  exact pow_le_pow_right₀ (by exact_mod_cast hn) hab

private theorem HasRemainder.scalar {f : ℕ → ℝ} {c : ℝ} {k : ℕ}
    (hf : HasRemainder f c k) (r : ℝ) : HasRemainder (fun n => r * f n) (r*c) k := by
  unfold HasRemainder at *
  exact (hf.const_mul_left r).congr (fun n => by ring) (fun _ => rfl)

private theorem HasRemainder.add {f g : ℕ → ℝ} {a b : ℝ} {k : ℕ}
    (hf : HasRemainder f a k) (hg : HasRemainder g b k) :
    HasRemainder (fun n => f n + g n) (a+b) k := by
  unfold HasRemainder at *
  exact (hf.add hg).congr (fun n => by ring) (fun _ => rfl)

private theorem HasRemainder.sub {f g : ℕ → ℝ} {a b : ℝ} {k : ℕ}
    (hf : HasRemainder f a k) (hg : HasRemainder g b k) :
    HasRemainder (fun n => f n - g n) (a-b) k := by
  unfold HasRemainder at *
  exact (hf.sub hg).congr (fun n => by ring) (fun _ => rfl)

private theorem HasRemainder.mul {f g : ℕ → ℝ} {a b : ℝ} {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hf : HasRemainder f a k) (hg : HasRemainder g b l) :
    HasRemainder (fun n => f n * g n) (a*b) (k+l) := by
  unfold HasRemainder at *
  have ha := (isBigO_refl (power k) atTop).const_mul_left a
  have hb := (isBigO_refl (power l) atTop).const_mul_left b
  have hg' : g =O[atTop] power l :=
    ((hg.trans (power_order (Nat.sub_le _ _))).add hb).congr (fun n => by ring) (fun _ => rfl)
  have h₁ := (hf.mul hg').congr (fun _ => rfl)
    (show ∀ n, power (k-1) n * power l n = power (k+l-1) n by
      intro n
      unfold power
      rw [← pow_add,show k-1+l=k+l-1 by omega])
  have h₂ := (ha.mul hg).congr (fun _ => rfl)
    (show ∀ n, power k n * power (l-1) n = power (k+l-1) n by
      intro n
      unfold power
      rw [← pow_add,show k+(l-1)=k+l-1 by omega])
  refine (h₁.add h₂).congr ?_ (fun _ => rfl)
  intro n
  rw [show power (k+l) n = power k n * power l n by unfold power; rw [pow_add]]
  ring

private theorem HasRemainder.congr {f g : ℕ → ℝ} {c : ℝ} {k : ℕ}
    (hf : HasRemainder f c k) (hfg : f =ᶠ[atTop] g) : HasRemainder g c k :=
  hf.congr' (hfg.mono fun n h => by dsimp; rw [h]) EventuallyEq.rfl

private theorem linear_remainder {f : ℕ → ℝ} {b K : ℝ}
    (hf : ∀ᶠ n in atTop, |f n - b*(n:ℝ)| ≤ K) : HasRemainder f b 1 := by
  apply isBigO_iff.mpr
  refine ⟨K,?_⟩
  filter_upwards [hf] with n hn
  simpa [power,Real.norm_eq_abs] using hn

private theorem product_remainder (v : ℕ → ℕ → ℝ) (b : ℝ)
    (hv : ∀ i, HasRemainder (v i) b 1) {k : ℕ} (hk : 1 ≤ k) :
    HasRemainder (fun n => ∏ i ∈ range k, v i n) (b^k) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 1 ≤ k
    · simpa [Finset.prod_range_succ,pow_succ,Nat.succ_eq_add_one] using (ih h).mul h (by decide) (hv k)
    · have he : k=0 := by omega
      subst k
      simpa using hv 0

private theorem choose_remainder {f : ℕ → ℕ} {b K : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hfn : Tendsto f atTop atTop)
    (hf : ∀ᶠ n in atTop, |(f n:ℝ) - b*(n:ℝ)| ≤ K) :
    HasRemainder (fun n => ((f n).choose k:ℝ)) (b^k / k.factorial) k := by
  let v (i n : ℕ) : ℝ := (f n:ℝ) - i
  have hv (i : ℕ) : HasRemainder (v i) b 1 := by
    apply linear_remainder (K := K+i)
    filter_upwards [hf] with n hn
    calc
      _ = |((f n:ℝ)-b*n)-(i:ℝ)| := by dsimp [v]; ring_nf
      _ ≤ |(f n:ℝ)-b*n| + |(i:ℝ)| := by simpa using (abs_sub_le ((f n:ℝ)-b*n) 0 (i:ℝ))
      _ ≤ K+i := by simpa using add_le_add_right hn (i:ℝ)
  have ht := (product_remainder v b hv hk).scalar ((k.factorial:ℝ)⁻¹)
  have heq : ((k.factorial:ℝ)⁻¹)*b^k = b^k/k.factorial := by ring
  rw [heq] at ht
  apply ht.congr
  filter_upwards [hfn.eventually_ge_atTop k] with n hn
  have hprod : ∏ i ∈ range k, v i n = ((f n).descFactorial k:ℝ) := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hn)]
  rw [hprod,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,
    inv_mul_cancel₀ (by positivity : (k.factorial:ℝ) ≠ 0),one_mul]

private theorem div_error (m : ℕ) (hm : 0 < m) :
    ∀ n : ℕ, |((n/m : ℕ):ℝ) - (1/(m:ℝ))*n| ≤ 1 := by
  intro n
  have hmr : (0:ℝ) < m := by positivity
  have hlo : ((n/m : ℕ):ℝ)*m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  have hup : (n:ℝ) ≤ (((n/m : ℕ):ℝ)+1)*m := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (n/m))).le
  have hl := (le_div_iff₀ hmr).2 hlo
  have hu := (div_le_iff₀ hmr).2 hup
  rw [one_div,mul_comm ((m:ℝ)⁻¹),← div_eq_mul_inv]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem half_tail_error (n : ℕ) :
    |((n-n/2 : ℕ):ℝ) - (1/2:ℝ)*n| ≤ 1 := by
  have hd := div_error 2 (by decide) n
  norm_num only [Nat.cast_ofNat] at hd
  rw [Nat.cast_sub (by omega : n/2 ≤ n)]
  convert hd using 1
  rw [← abs_neg]
  congr 1
  ring

private theorem ballot_remainder (h : ℕ) (hh : 3 ≤ h) {f : ℕ → ℕ} {b K : ℝ}
    (hfn : Tendsto f atTop atTop)
    (hf : ∀ᶠ n in atTop, |(f n:ℝ)-b*(n:ℝ)| ≤ K) :
    HasRemainder (fun n => (ballotBound h (f n):ℝ)) (ballotCoefficient h*b^degree h) (degree h) := by
  have hd : 1 ≤ degree h := by unfold degree; omega
  have hlt : h-2 ≤ degree h := by unfold degree; omega
  have ht := (choose_remainder hd hfn hf).scalar (((degree h).choose (h-2):ℕ):ℝ)
  have hc := Nat.choose_mul_factorial_mul_factorial hlt
  rw [show degree h-(h-2)=h+1 by unfold degree; omega] at hc
  have hc' : (((degree h).choose (h-2):ℕ):ℝ) * (h-2).factorial * (h+1).factorial =
      ((degree h).factorial:ℝ) := by exact_mod_cast hc
  have hcoef : (((degree h).choose (h-2):ℕ):ℝ) * (b^degree h/(degree h).factorial) =
      ballotCoefficient h*b^degree h := by
    unfold ballotCoefficient
    field_simp
    rw [← hc']
    ring
  rw [hcoef] at ht
  simpa only [ballotBound,Nat.cast_mul] using ht

private theorem error_remainder (h : ℕ) {f : ℕ → ℕ} (hf : ∀ n, f n ≤ n) :
    HasRemainder (fun n => (witnessError h (f n):ℝ)) 0 (degree h) := by
  apply isBigO_iff.mpr
  refine ⟨((errorFactor h+1:ℕ):ℝ)*(2:ℝ)^(degree h-1),?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlo : ((f n:ℕ):ℝ)+1 ≤ 2*(n:ℝ) := by
    have hr : (f n:ℝ) ≤ n := by exact_mod_cast hf n
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo (degree h-1))
    (show 0 ≤ ((errorFactor h+1:ℕ):ℝ) by positivity)
  rw [mul_pow,← mul_assoc] at he
  change ‖(witnessError h (f n):ℝ)-0*power (degree h) n‖ ≤ _
  rw [zero_mul,sub_zero,Real.norm_of_nonneg (by positivity : 0 ≤ (witnessError h (f n):ℝ)),
    Real.norm_of_nonneg (by unfold power; positivity)]
  simpa only [power,witnessError,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow] using he

private theorem box_remainder (h : ℕ) (hh : 3 ≤ h) :
    HasRemainder (fun n => (excludedBox h n:ℝ)) (boxCoefficient h) (degree h) := by
  have hq := choose_remainder (k := h) (by omega) (tendsto_div_nat 4 (by decide))
    (Eventually.of_forall (div_error 4 (by decide)))
  have htail : Tendsto (fun n : ℕ => n-n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have hl := choose_remainder (k := h-1) (by omega) htail (Eventually.of_forall half_tail_error)
  have ht := (hq.mul (by omega) (by omega) hl).scalar ((h-1:ℕ):ℝ)
  have hd : h+(h-1)=degree h := by unfold degree; omega
  rw [hd] at ht
  have he : ((h-1:ℕ):ℝ) * ((1/(4:ℝ))^h / h.factorial * ((1/2:ℝ)^(h-1)/(h-1).factorial)) =
      boxCoefficient h := by unfold boxCoefficient; rw [div_mul_div_comm]
  norm_num only [Nat.cast_ofNat] at ht
  rw [he] at ht
  simpa only [excludedBox,Nat.cast_mul] using ht

/-- For each fixed order, a single constant bounds the full lower-order remainder. -/
theorem greedy_bound_with_remainder (h : ℕ) (hh : 3 ≤ h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ n ≥ N,
      (greedy h n:ℝ) ≤ (ballotCoefficient h-boxCoefficient h)*(n:ℝ)^degree h +
        K*(n:ℝ)^(degree h-1) := by
  let C := ballotCoefficient h
  let D := boxCoefficient h
  let d := degree h
  let a : ℝ := (h:ℝ)*((h-1:ℕ):ℝ)
  have hb := ballot_remainder h hh tendsto_id (K := 0) (b := 1)
    (Eventually.of_forall fun _ : ℕ => by simp)
  simp only [id_eq,one_pow,mul_one] at hb
  have hr := ballot_remainder h hh (tendsto_div_nat 2 (by decide))
    (Eventually.of_forall (div_error 2 (by decide)))
  have hq := ballot_remainder h hh (tendsto_div_nat 4 (by decide))
    (Eventually.of_forall (div_error 4 (by decide)))
  have he := error_remainder h (f := id) (fun _ => le_rfl)
  have heq := error_remainder h (f := fun n => n/4) (fun n => by omega)
  have hlow : HasRemainder (threshold h)
      (C-C*(1/2:ℝ)^d+a*(C*(1/4:ℝ)^d)) d := by
    have ht := (((hb.sub hr).add he).add ((hq.add heq).scalar a))
    change HasRemainder (fun n =>
      (ballotBound h n:ℝ) - ballotBound h (n/2) + witnessError h n +
        a*((ballotBound h (n/4):ℝ)+witnessError h (n/4))) _ _
    simpa only [id_eq,add_zero,Nat.cast_ofNat] using ht
  have hhigh : HasRemainder (fun n => (ballotBound h n:ℝ)+witnessError h n-excludedBox h n)
      (C-D) d := by
    simpa only [add_zero,id_eq,C,D,d] using (hb.add he).sub (box_remainder h hh)
  have hcoef : C-C*(1/2:ℝ)^d+a*(C*(1/4:ℝ)^d) ≤ C-D := by
    have hl := low_threshold_lt h hh
    change C*(1-(1/2:ℝ)^d+a*(1/4:ℝ)^d) < C-D at hl
    linarith only [hl]
  obtain ⟨K₁,h₁⟩ := isBigO_iff.mp hlow
  obtain ⟨K₂,h₂⟩ := isBigO_iff.mp hhigh
  let K := max 0 (max K₁ K₂)
  refine ⟨K,le_max_left _ _,eventually_atTop.mp ?_⟩
  filter_upwards [h₁,h₂] with n hn₁ hn₂
  have hn : 0 ≤ power (d-1) n := by unfold power; positivity
  have hd : 0 ≤ power d n := by unfold power; positivity
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hn] at hn₁ hn₂
  have hh₁ := (le_abs_self _).trans hn₁
  have hh₂ := (le_abs_self _).trans hn₂
  have hk₁ : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk₂ : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have h₁' := mul_le_mul_of_nonneg_right hk₁ hn
  have h₂' := mul_le_mul_of_nonneg_right hk₂ hn
  have hgap := mul_le_mul_of_nonneg_right hcoef hd
  have hv := finite_improved h hh n
  change (greedy h n:ℝ) ≤ (C-D)*power d n+K*power (d-1) n
  refine hv.trans (max_le ?_ ?_) <;> linarith

#print axioms choose_remainder
#print axioms greedy_bound_with_remainder

end MathLab.GreedyBh
