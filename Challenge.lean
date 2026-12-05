module

public import Mathlib

/-! The definitions used by the challenge are reproduced from the proof modules
so the statement can be elaborated in an isolated environment. -/

@[expose] public section
namespace MathLab.GreedyBh

def IsBh (h : ℕ) (A : Set ℕ) : Prop :=
  ∀ U V : Multiset ℕ, U.card = h → V.card = h →
    (∀ u ∈ U, u ∈ A) → (∀ v ∈ V, v ∈ A) → U.sum = V.sum → U = V

theorem rejection_witness {h x : ℕ} {A : Set ℕ}
    (hzero : 0 ∈ A) (hA : IsBh h A) (hbad : ¬ IsBh h (A ∪ {x})) :
    ∃ r : ℕ, 0 < r ∧ ∃ L R : Multiset ℕ,
      L.card + r = h ∧ R.card = h ∧
      (∀ u ∈ L, u ∈ A) ∧ (∀ v ∈ R, v ∈ A) ∧ r*x + L.sum = R.sum := by
  classical
  unfold IsBh at hbad
  push Not at hbad
  obtain ⟨U,V,hU,hV,hmU,hmV,hs,hne⟩ := hbad
  wlog hle : V.count x ≤ U.count x generalizing U V
  · exact this V U hV hU hmV hmU hs.symm (Ne.symm hne) (le_of_lt (Nat.lt_of_not_ge hle))
  let old (S : Multiset ℕ) := S.filter (· ≠ x)
  have hsplit (S : Multiset ℕ) : Multiset.replicate (S.count x) x + old S = S := by
    rw [← Multiset.filter_eq']
    exact Multiset.filter_add_not _ _
  have hcard (S : Multiset ℕ) : S.count x + (old S).card = S.card := by
    simpa only [Multiset.card_add, Multiset.card_replicate] using
      congrArg Multiset.card (hsplit S)
  have hsum (S : Multiset ℕ) : S.count x * x + (old S).sum = S.sum := by
    simpa using congrArg Multiset.sum (hsplit S)
  let pad := Multiset.replicate (V.count x) 0
  let L := pad + old U
  let R := pad + old V
  have hpadcard : pad.card = V.count x := by simp [pad]
  have hpadsum : pad.sum = 0 := by simp [pad]
  have hLc : L.card = V.count x + (old U).card := by
    simp only [L, Multiset.card_add, hpadcard]
  have hRc : R.card = h := by
    simp only [R, Multiset.card_add, hpadcard, hcard, hV]
  have hLs : L.sum = (old U).sum := by simp only [L, Multiset.sum_add, hpadsum, zero_add]
  have hRs : R.sum = (old V).sum := by simp only [R, Multiset.sum_add, hpadsum, zero_add]
  have hm (S : Multiset ℕ) (hS : ∀ y ∈ S, y ∈ A ∪ {x}) :
      ∀ y ∈ pad + old S, y ∈ A := by
    intro y hy
    rcases Multiset.mem_add.mp hy with hy | hy
    · have he := Multiset.eq_of_mem_replicate hy
      simpa [he] using hzero
    · obtain ⟨hy, hnot⟩ := Multiset.mem_filter.mp hy
      rcases hS y hy with hy | hy
      · exact hy
      · exact False.elim (hnot hy)
  let r := U.count x - V.count x
  have hr : r + V.count x = U.count x := Nat.sub_add_cancel hle
  have hcount : L.card + r = h := by
    rw [hLc, ← hU, ← hcard U, ← hr]
    ac_rfl
  have heq : r*x + L.sum = R.sum := by
    rw [← hsum U, ← hsum V, ← hr, Nat.add_mul] at hs
    rw [hLs, hRs]
    apply Nat.add_left_cancel (n := V.count x * x)
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs
  have hpos : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hc : L.card = h := by simpa only [hz,add_zero] using hcount
    have hsame := hA L R hc hRc (hm U hmU) (hm V hmV) (by simpa [hz] using heq)
    have hold : old U = old V := add_left_cancel hsame
    have hsamecount : U.count x = V.count x := by
      simpa only [hz, zero_add] using hr.symm
    apply hne
    rw [← hsplit U, ← hsplit V, hsamecount, hold]
  exact ⟨r,hpos,L,R,hcount,hRc,hm U hmU,hm V hmV,heq⟩


structure Prefix (h : ℕ) where
  marks : Finset ℕ
  last : ℕ
  zero_mem : 0 ∈ marks
  last_mem : last ∈ marks
  le_last : ∀ a ∈ marks, a ≤ last
  bh : IsBh h marks

def initial (h : ℕ) : Prefix h where
  marks := {0}
  last := 0
  zero_mem := by simp
  last_mem := by simp
  le_last := by simp
  bh := by
    intro U V hU hV hmu hmv _
    have hu := (Multiset.eq_replicate_card (a := (0 : ℕ)) (s := U)).mpr
      (fun u hu => by simpa using hmu u hu)
    have hv := (Multiset.eq_replicate_card (a := (0 : ℕ)) (s := V)).mpr
      (fun v hv => by simpa using hmv v hv)
    rw [hu, hv, hU, hV]

theorem isBh_insert_of_large {h : ℕ} (P : Prefix h) {x : ℕ} (hx : h * P.last < x) :
    IsBh h (insert x P.marks : Finset ℕ) := by
  by_contra hbad
  have hunion : (↑(insert x P.marks) : Set ℕ) = (P.marks : Set ℕ) ∪ {x} := by
    ext y
    simp
  rw [hunion] at hbad
  obtain ⟨r, hr, L, R, _, hRc, _, hR, hsum⟩ := rejection_witness P.zero_mem P.bh hbad
  have hupper : R.sum ≤ h * P.last := by
    simpa [hRc, nsmul_eq_mul] using
      (R.sum_le_card_nsmul P.last (fun a ha => P.le_last _ (hR a ha)))
  have hlower := Nat.mul_le_mul_right x hr
  rw [Nat.one_mul] at hlower
  exact (not_lt_of_ge (le_trans hlower (le_trans
    (Nat.le_add_right _ _) (hsum.symm ▸ hupper)))) hx

theorem exists_next {h : ℕ} (P : Prefix h) :
    ∃ x, P.last < x ∧ IsBh h (insert x P.marks : Finset ℕ) :=
  ⟨max P.last (h * P.last) + 1, Nat.lt_succ_of_le (le_max_left _ _),
    isBh_insert_of_large P (Nat.lt_succ_of_le (le_max_right _ _))⟩

noncomputable def advance {h : ℕ} (P : Prefix h) : Prefix h := by
  classical
  let x := Nat.find (exists_next P)
  have hx : P.last < x ∧ IsBh h (insert x P.marks : Finset ℕ) := Nat.find_spec (exists_next P)
  exact
    { marks := insert x P.marks
      last := x
      zero_mem := Finset.mem_insert_of_mem P.zero_mem
      last_mem := Finset.mem_insert_self _ _
      le_last := fun a ha => by
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact le_rfl
        · exact (P.le_last _ ha).trans (le_of_lt hx.1)
      bh := hx.2 }

noncomputable def stage (h : ℕ) : ℕ → Prefix h
  | 0 => initial h
  | n+1 => advance (stage h n)

noncomputable def greedy (h n : ℕ) : ℕ := (stage h n).last

def degree (h : ℕ) : ℕ := 2*h-1

noncomputable def ballotCoefficient (h : ℕ) : ℝ :=
  1 / ((h-2).factorial * (h+1).factorial : ℝ)

noncomputable def boxCoefficient (h : ℕ) : ℝ :=
  ((h-1:ℕ):ℝ) * ((1/4 : ℝ)^h * (1/2 : ℝ)^(h-1) / (h.factorial * (h-1).factorial : ℝ))

end MathLab.GreedyBh

public section

namespace GreedyBhPalomar
open MathLab.GreedyBh

theorem fixed_order_bound (h : ℕ) (hh : 3 ≤ h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ n ≥ N,
      (greedy h n : ℝ) ≤ (ballotCoefficient h - boxCoefficient h) * (n : ℝ)^degree h
        + K * (n : ℝ)^(degree h - 1) :=
  by
  sorry

end GreedyBhPalomar
