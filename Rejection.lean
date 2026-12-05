module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Tactic

@[expose] public section

/-! A repeated insertion value in a failed \(\mathcal B_h\) extension. -/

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

#print axioms rejection_witness

end MathLab.GreedyBh
