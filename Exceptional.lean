module

public import Greedy
public import Words

@[expose] public section

/-! All witness equations with fewer than \(2h-1\) distinct nonzero marks
are covered by a single family of polynomially many candidates. -/

namespace MathLab.GreedyBh

open Finset Multiset
open scoped BigOperators

def support (L R : Multiset ℕ) : Finset ℕ := (L+R).toFinset.erase 0

theorem support_card_le (L R : Multiset ℕ) :
    (support L R).card ≤ L.card+R.card := by
  exact (Finset.card_erase_le).trans (by simpa using (L+R).toFinset_card_le)

theorem support_mem {L R : Multiset ℕ} {x : ℕ} :
    x ∈ support L R ↔ x ≠ 0 ∧ (x ∈ L ∨ x ∈ R) := by
  simp [support]

theorem full_support {L R : Multiset ℕ} (hc : (support L R).card = L.card+R.card) :
    (L+R).Nodup ∧ 0 ∉ L+R := by
  have hb : (L+R).toFinset.card ≤ (L+R).card := (L+R).toFinset_card_le
  have ht : (L+R).toFinset.card = (L+R).card := by
    have hle := Finset.card_erase_le (a := 0) (s := (L+R).toFinset)
    change (support L R).card ≤ _ at hle
    rw [hc,Multiset.card_add] at *
    omega
  have hzero : 0 ∉ L+R := by
    intro hz
    have hdel := Finset.card_erase_add_one (Multiset.mem_toFinset.mpr hz)
    change (support L R).card+1 = _ at hdel
    rw [hc,ht,Multiset.card_add] at hdel
    omega
  exact ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp ht,hzero⟩

theorem weighted_sum (S : Finset ℕ) (V : Multiset ℕ)
    (hS : ∀ a ∈ V, a ≠ 0 → a ∈ S) : ∑ a ∈ S, V.count a * a = V.sum := by
  calc
    ∑ a ∈ S, V.count a * a = ∑ a ∈ S ∪ V.toFinset, V.count a * a := by
      apply Finset.sum_subset Finset.subset_union_left
      intro a ha hn
      by_cases hz : a = 0
      · simp [hz]
      · by_cases hm : a ∈ V
        · exact (hn (hS a hm hz)).elim
        · simp [Multiset.count_eq_zero_of_notMem hm]
    _ = ∑ a ∈ V.toFinset, V.count a * a := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro a _ ha
      rw [Multiset.count_eq_zero_of_notMem (fun hm => ha (Multiset.mem_toFinset.mpr hm)),zero_mul]
    _ = V.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_map_count V (fun a : ℕ => a)).symm

abbrev SmallSource (h : ℕ) (A : Finset ℕ) :=
  Σ k : Fin (degree h), Fin (h+1) × (Fin k.val → (↥A × Fin (h+1) × Fin (h+1)))

def evalSmall {h : ℕ} {A : Finset ℕ} (s : SmallSource h A) : ℕ :=
  ((∑ i, (s.2.2 i).2.1.val * (s.2.2 i).1.val) -
    ∑ i, (s.2.2 i).2.2.val * (s.2.2 i).1.val) / s.2.1.val

def smallValues (h : ℕ) (A : Finset ℕ) : Finset ℕ := Finset.univ.image (evalSmall (h:=h) (A:=A))

theorem mem_smallValues {h r x : ℕ} {A : Finset ℕ} (L R : Multiset ℕ)
    (hr : 0 < r) (hc : L.card+r=h) (hd : R.card=h)
    (hL : ∀ a ∈ L, a ∈ A) (hR : ∀ a ∈ R, a ∈ A)
    (he : r*x+L.sum=R.sum) (hs : (support L R).card < degree h) :
    x ∈ smallValues h A := by
  classical
  let S := support L R
  have sub : S ⊆ A := by
    intro a ha
    rcases (support_mem.mp ha).2 with h | h
    · exact hL a h
    · exact hR a h
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let tag (a : ↥S) : ↥A × Fin (h+1) × Fin (h+1) :=
    (⟨a.val,sub a.property⟩, ⟨R.count a.val, by have := R.count_le_card a.val; omega⟩,
      ⟨L.count a.val, by have := L.count_le_card a.val; omega⟩)
  let s : SmallSource h A :=
    ⟨⟨S.card,hs⟩,⟨r,by omega⟩,fun i => tag (e i)⟩
  apply Finset.mem_image.mpr
  refine ⟨s,Finset.mem_univ _,?_⟩
  have countR : (∑ a ∈ S, R.count a * a) = R.sum :=
    weighted_sum _ _ (fun a ha hn => support_mem.mpr ⟨hn,Or.inr ha⟩)
  have countL : (∑ a ∈ S, L.count a * a) = L.sum :=
    weighted_sum _ _ (fun a ha hn => support_mem.mpr ⟨hn,Or.inl ha⟩)
  have sumR : (∑ i, R.count (e i).val * (e i).val) = R.sum := by
    calc
      _ = ∑ a : ↥S, R.count a.val * a.val :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ a ∈ S, R.count a * a := Finset.sum_coe_sort S (fun a : ℕ => R.count a * a)
      _ = R.sum := countR
  have sumL : (∑ i, L.count (e i).val * (e i).val) = L.sum := by
    calc
      _ = ∑ a : ↥S, L.count a.val * a.val :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ a ∈ S, L.count a * a := Finset.sum_coe_sort S (fun a : ℕ => L.count a * a)
      _ = L.sum := countL
  change ((∑ i, R.count (e i).val * (e i).val) -
    ∑ i, L.count (e i).val * (e i).val) / r = x
  rw [sumR,sumL,← he,Nat.add_sub_cancel,Nat.mul_comm,Nat.mul_div_cancel _ hr]

def errorFactor (h : ℕ) : ℕ :=
  degree h * ((h+1) * ((h+1)*(h+1))^(degree h-1))

theorem card_smallValues (h : ℕ) (A : Finset ℕ) (ha : 0 < A.card) :
    (smallValues h A).card ≤ errorFactor h * A.card^(degree h-1) := by
  unfold smallValues
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (degree h), (h+1)*(A.card*((h+1)*(h+1)))^(degree h-1) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_coe]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos ha (by positivity)) (by omega : i.val ≤ degree h-1))
    _ = _ := by simp [errorFactor,mul_pow,mul_left_comm,mul_comm]

#print axioms mem_smallValues
#print axioms card_smallValues

end MathLab.GreedyBh
