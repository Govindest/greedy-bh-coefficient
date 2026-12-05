module

public import Exceptional
public import WitnessBounds

@[expose] public section

/-! Represent distinct nonzero witness entries by a sorted finite set and a sign word. -/

namespace MathLab.GreedyBh

open Finset DyckStep
open scoped BigOperators

def stepSign : DyckStep → ℤ
  | U => 1
  | D => -1

theorem list_sign_sum (w : List DyckStep) :
    (w.map stepSign).sum = (w.count U : ℤ) - w.count D := by
  induction w with
  | nil => simp
  | cons s t ih => cases s <;> simp_all [stepSign] <;> omega

theorem take_sign_sum (w : List DyckStep) {k : ℕ} (hk : k ≤ w.length) :
    ∑ i ∈ range k, stepSign (w[i]?.getD D) =
      ((w.take k).count U : ℤ) - (w.take k).count D := by
  have ht : (w.take k).length = k := by simp [List.length_take,min_eq_left hk]
  have hlist : (w.take k).map stepSign =
      List.ofFn (fun i : Fin k => stepSign (w[i.val]?.getD D)) := by
    apply List.ext_getElem
    · exact by simp [hk]
    · intro i hi hj
      have hlt : i < k := by simpa using hj
      have hlt' : i < w.length := lt_of_lt_of_le hlt hk
      simp [List.getElem_take,List.getElem?_eq_getElem hlt']
  rw [← list_sign_sum, hlist,List.sum_ofFn]
  exact (Fin.sum_univ_eq_sum_range (fun i => stepSign (w[i]?.getD D)) k).symm

abbrev MarkSets (h : ℕ) (A : Finset ℕ) := ↥(A.powersetCard (degree h))

abbrev Leading (h : ℕ) (A : Finset ℕ) := MarkSets h A × Eligible h

theorem rankCard {h : ℕ} {A : Finset ℕ} (S : MarkSets h A) : S.val.card = degree h :=
  (Finset.mem_powersetCard.mp S.property).2

def nthMark {h : ℕ} {A : Finset ℕ} (S : MarkSets h A) : Fin (degree h) ↪o ℕ :=
  S.val.orderEmbOfFin (rankCard S)

theorem nthMark_mem {h : ℕ} {A : Finset ℕ} (S : MarkSets h A) (i : Fin (degree h)) :
    nthMark S i ∈ S.val := by
  rw [← SetLike.mem_coe, ← Finset.range_orderEmbOfFin S.val (rankCard S)]
  exact ⟨i,rfl⟩

theorem nthMark_surj {h : ℕ} {A : Finset ℕ} (S : MarkSets h A) {a : ℕ}
    (ha : a ∈ S.val) : ∃ i, nthMark S i = a := by
  change a ∈ (S.val : Set ℕ) at ha
  rwa [← Finset.range_orderEmbOfFin S.val (rankCard S)] at ha

def score {h : ℕ} {A : Finset ℕ} (S : MarkSets h A) (w : Words h) : ℤ :=
  ∑ i : Fin (degree h), (nthMark S i : ℤ) * stepSign (w.1[i.val]?.getD D)

def value {h : ℕ} {A : Finset ℕ} (q : Leading h A) : ℕ := (score q.1 q.2.1).toNat

theorem nonnegative_score_le_last {h : ℕ} (hh : 1 ≤ h) {A : Finset ℕ}
    (S : MarkSets h A) (w : Words h) (hn : Nonnegative w.1) :
    score S w ≤ nthMark S ⟨degree h-1, by unfold degree; omega⟩ := by
  have hd : (degree h-1)+1 = degree h := by unfold degree; omega
  have hlen := word_length hh w
  let a : ℕ → ℤ := fun i =>
    nthMark S ⟨min i (degree h-1), by have := min_le_right i (degree h-1); omega⟩
  let s : ℕ → ℤ := fun i => stepSign (w.1[i]?.getD D)
  have hm : Monotone a := by
    intro i j hij
    dsimp [a]
    apply Int.ofNat_le.mpr
    apply (nthMark S).monotone
    exact min_le_min_right _ hij
  have hp (j : ℕ) (hj : j < degree h-1) : 0 ≤ ∑ i ∈ range (j+1), s i := by
    dsimp [s]
    rw [take_sign_sum _ (by omega)]
    exact sub_nonneg.mpr (by exact_mod_cast hn (j+1))
  have ht : ∑ i ∈ range ((degree h-1)+1), s i = 1 := by
    dsimp [s]
    rw [hd,take_sign_sum _ (by omega),← hlen,List.take_length,w.2.1,w.2.2]
    omega
  have he := signed_sum_le_last a s (degree h-1) hm hp ht
  rw [hd] at he
  unfold score
  calc
    _ = ∑ i ∈ range (degree h), a i * s i := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i.val ≤ degree h-1 := by have := i.isLt; omega
      simp [a,s,min_eq_left hle]
    _ ≤ _ := by simpa [a] using he

def label {h : ℕ} {A : Finset ℕ} (S : MarkSets h A) (P : Finset ℕ) :
    Fin (degree h) → DyckStep := fun i => if nthMark S i ∈ P then U else D

theorem label_image {h : ℕ} {A : Finset ℕ} (S : MarkSets h A)
    {P : Finset ℕ} (hP : P ⊆ S.val) :
    ((univ : Finset (Fin (degree h))).filter (fun i => nthMark S i ∈ P)).image
      (nthMark S) = P := by
  ext a
  constructor
  · rintro ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2
  · intro ha
    obtain ⟨i,rfl⟩ := nthMark_surj S (hP ha)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩

def partitionWord {h : ℕ} (hh : 1 ≤ h) {A : Finset ℕ} (S : MarkSets h A)
    (P : Finset ℕ) (hP : P ⊆ S.val) (hc : P.card=h) : Words h := by
  have hu : (List.ofFn (label S P)).count U = h := by
    rw [count_ofFn_eq]
    have he : (univ.filter (fun i => label S P i = U)) =
        ((univ : Finset (Fin (degree h))).filter (fun i => nthMark S i ∈ P)) := by
      ext i
      by_cases hi : nthMark S i ∈ P <;> simp [label, hi]
    rw [he,← Finset.card_image_of_injective _ (nthMark S).injective,label_image S hP,hc]
  refine ⟨List.ofFn (label S P),hu,?_⟩
  have he := counts_add (List.ofFn (label S P))
  rw [hu,List.length_ofFn] at he
  have hd : degree h = h+(h-1) := by unfold degree; omega
  omega

theorem partitionScore {h : ℕ} (hh : 1 ≤ h) {A : Finset ℕ} (S : MarkSets h A)
    (P Q : Finset ℕ) (hP : P ⊆ S.val) (hc : P.card=h)
    (hQ : Q = S.val \ P) :
    score S (partitionWord hh S P hP hc) =
      (∑ x ∈ P, (x : ℤ)) - ∑ x ∈ Q, (x : ℤ) := by
  classical
  unfold score
  simp only [partitionWord,List.getElem?_ofFn, Fin.isLt, dite_true, Option.getD_some]
  rw [← label_image S hP]
  have hi : ((univ : Finset (Fin (degree h))).filter (fun i => nthMark S i ∉ P)).image
      (nthMark S) = Q := by
    rw [hQ]
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_sdiff.mpr ⟨nthMark_mem S i,(Finset.mem_filter.mp hi).2⟩
    · intro ha
      obtain ⟨haS,haP⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨i,rfl⟩ := nthMark_surj S haS
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,haP⟩,rfl⟩
  rw [← hi,Finset.sum_image (nthMark S).injective.injOn,
    Finset.sum_image (nthMark S).injective.injOn]
  rw [← Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (degree h))))
    (p := fun i => nthMark S i ∈ P)]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp [label,stepSign,(Finset.mem_filter.mp hi).2]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [label,stepSign,(Finset.mem_filter.mp hi).2]

theorem score_le_mul {h : ℕ} (hh : 1 ≤ h) {A : Finset ℕ}
    (S : MarkSets h A) (w : Words h) {b : ℕ} (hb : ∀ a ∈ S.val, a ≤ b) :
    score S w ≤ (h : ℤ) * b := by
  classical
  let step (i : Fin (degree h)) := w.val[i.val]?.getD D
  have hlist : List.ofFn step = w.val := by
    apply List.ext_getElem
    · simp [word_length hh w]
    · intro i hi hj
      simp [step,List.getElem?_eq_getElem hj]
  have hc := w.property.1
  rw [← hlist,count_ofFn_eq] at hc
  unfold score
  calc
    _ ≤ ∑ i : Fin (degree h), if step i = U then (b:ℤ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      change (nthMark S i : ℤ) * stepSign (step i) ≤ _
      cases hs : step i with
      | U =>
        simpa [hs,stepSign] using (show (nthMark S i : ℤ) ≤ b by
          exact_mod_cast hb _ (nthMark_mem S i))
      | D => simp [hs,stepSign]
    _ = _ := by
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,hc,nsmul_eq_mul]

theorem partition_step {h : ℕ} (hh : 1 ≤ h) {A : Finset ℕ}
    (S : MarkSets h A) (P : Finset ℕ) (hP : P ⊆ S.val) (hc : P.card=h)
    (i : Fin (degree h)) :
    ((partitionWord hh S P hP hc).val[i.val]?.getD D = U) ↔ nthMark S i ∈ P := by
  simp only [partitionWord,List.getElem?_ofFn,Fin.isLt,dite_true,Option.getD_some]
  by_cases hi : nthMark S i ∈ P <;> simp [label,hi]

theorem partition_eligible_of_min {h : ℕ} (hh : 1 ≤ h) {A : Finset ℕ}
    (S : MarkSets h A) (P : Finset ℕ) (hP : P ⊆ S.val) (hc : P.card=h)
    (hm : nthMark S ⟨0,by unfold degree; omega⟩ ∉ P) :
    ¬Nonnegative (partitionWord hh S P hP hc).val := by
  intro hn
  specialize hn 1
  have he : (List.ofFn (label S P)).take 1 = [D] := by
    apply List.ext_getElem
    · simp
      unfold degree
      omega
    · intro i hi hj
      have h0 : i = 0 := by simpa using hj
      subst i
      simp [label,hm]
  change ((List.ofFn (label S P)).take 1).count D ≤ _ at hn
  rw [show (partitionWord hh S P hP hc).val = List.ofFn (label S P) by rfl,he] at hn
  simp at hn

#print axioms nonnegative_score_le_last
#print axioms partitionScore

end MathLab.GreedyBh
