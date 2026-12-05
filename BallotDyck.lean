module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
Private (claude-code). Ineligible greedy-B_h sign words are Dyck prefixes:
words with `h` plus signs (U), `h - 1` minus signs (D) and every prefix nonnegative
correspond bijectively to Dyck words of semilength `h` (append a final `D`).
Hence there are exactly `catalan h` of them (for `h ≥ 1`).
-/

open List DyckStep

namespace ClaudeBallot

/-- Sign words with `h` U's, `h-1` D's, every prefix nonnegative. -/
def Ineligible (h : ℕ) : Type :=
  {l : List DyckStep // l.count U = h ∧ l.count D = h - 1 ∧
    ∀ i, (l.take i).count D ≤ (l.take i).count U}

lemma take_append_single (l : List DyckStep) (s : DyckStep) (i : ℕ) :
    (l ++ [s]).take i = if i ≤ l.length then l.take i else l ++ [s] := by
  split_ifs with hi
  · exact take_append_of_le_length hi
  · push Not at hi
    exact take_of_length_le (by simp; omega)

/-- Append `D`. -/
def toDyck {h : ℕ} (hh : 1 ≤ h) (l : Ineligible h) : {p : DyckWord // p.semilength = h} :=
  ⟨⟨l.1 ++ [D], by simp [l.2.1, l.2.2.1]; omega, fun i => by
      rw [take_append_single]
      split_ifs
      · exact l.2.2.2 i
      · simp [l.2.1, l.2.2.1]; omega⟩,
   by simp [DyckWord.semilength, l.2.1]⟩

lemma dropLast_concat_D (p : DyckWord) (hp : p ≠ 0) :
    p.toList.dropLast ++ [D] = p.toList := by
  have hne : p.toList ≠ [] := DyckWord.toList_ne_nil.mpr hp
  conv_rhs => rw [← dropLast_append_getLast hne]
  rw [DyckWord.getLast_eq_D]

/-- Remove the final `D`. -/
def ofDyck {h : ℕ} (hh : 1 ≤ h) (p : {p : DyckWord // p.semilength = h}) : Ineligible h := by
  have hp : p.1 ≠ 0 := by
    intro h0; have := p.2; rw [h0] at this; simp at this; omega
  have key := dropLast_concat_D p.1 hp
  have cU : p.1.toList.count U = h := p.2
  have cD : p.1.toList.count D = h := by rw [← p.1.count_U_eq_count_D]; exact cU
  refine ⟨p.1.toList.dropLast, ?_, ?_, ?_⟩
  · have := congrArg (List.count U) key
    simp only [count_append, count_singleton] at this
    simp at this; omega
  · have := congrArg (List.count D) key
    simp only [count_append] at this
    simp at this; omega
  · intro i
    have := p.1.count_D_le_count_U i
    rw [← key, take_append_single] at this
    split_ifs at this with hi
    · exact this
    · push Not at hi
      rw [take_of_length_le hi.le]
      simp only [count_append] at this
      simp at this; omega

def equivDyck {h : ℕ} (hh : 1 ≤ h) : Ineligible h ≃ {p : DyckWord // p.semilength = h} where
  toFun := toDyck hh
  invFun := ofDyck hh
  left_inv l := by
    apply Subtype.ext
    simp [toDyck, ofDyck]
  right_inv p := by
    apply Subtype.ext; apply DyckWord.ext
    have hp : p.1 ≠ 0 := by
      intro h0; have := p.2; rw [h0] at this; simp at this; omega
    exact dropLast_concat_D p.1 hp

theorem card_ineligible {h : ℕ} (hh : 1 ≤ h) : Nat.card (Ineligible h) = catalan h := by
  rw [Nat.card_congr (equivDyck hh), Nat.card_eq_fintype_card,
    DyckWord.card_dyckWord_semilength_eq_catalan]

end ClaudeBallot

#print axioms ClaudeBallot.card_ineligible
