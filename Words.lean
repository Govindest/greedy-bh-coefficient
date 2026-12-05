module

public import BallotDyck
public import Mathlib

@[expose] public section

/-! Exact counting of the sign words allowed by the chronological constraint. -/

namespace MathLab.GreedyBh

open Finset List DyckStep

def degree (h : ℕ) : ℕ := 2*h-1

abbrev Words (h : ℕ) := {w : List DyckStep // w.count U = h ∧ w.count D = h-1}

def Nonnegative (w : List DyckStep) : Prop :=
  ∀ i, (w.take i).count D ≤ (w.take i).count U

abbrev Eligible (h : ℕ) := {w : Words h // ¬ Nonnegative w.1}

theorem counts_add (w : List DyckStep) : w.count U + w.count D = w.length := by
  induction w with
  | nil => simp
  | cons s t ih => cases s <;> simp_all <;> omega

theorem word_length {h : ℕ} (hh : 1 ≤ h) (w : Words h) : w.1.length = degree h := by
  have he := counts_add w.1
  rw [w.2.1,w.2.2] at he
  unfold degree
  omega

theorem count_ofFn_eq {α : Type*} [DecidableEq α] (m : ℕ) (f : Fin m → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter (fun i => f i = a)).card := by
  classical
  have hlist : List.ofFn f = (List.finRange m).map f := by
    simp [List.finRange,List.map_ofFn,Function.comp_def]
  rw [hlist,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _),
    List.toFinset_filter,List.toFinset_finRange]
  simp

def signList {m : ℕ} (P : Finset (Fin m)) : List DyckStep :=
  List.ofFn (fun i => if i ∈ P then U else D)

theorem count_signList_U {m : ℕ} (P : Finset (Fin m)) :
    (signList P).count U = P.card := by
  rw [signList,count_ofFn_eq]
  congr 1
  ext i
  by_cases hi : i ∈ P <;> simp [hi]

theorem count_signList_D {m : ℕ} (P : Finset (Fin m)) :
    (signList P).count D = m-P.card := by
  have h := counts_add (signList P)
  rw [count_signList_U] at h
  have hlen : (signList P).length = m := by simp [signList]
  rw [hlen] at h
  omega

noncomputable def wordsEquiv (h : ℕ) (hh : 1 ≤ h) :
    {s : Finset (Fin (degree h)) // s.card = h} ≃ Words h := by
  classical
  let f (s : {s : Finset (Fin (degree h)) // s.card = h}) : Words h :=
    ⟨signList s.1, (count_signList_U _).trans s.2, by
      rw [count_signList_D,s.2]
      unfold degree
      omega⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t he
    have hl : signList s.1 = signList t.1 := congrArg Subtype.val he
    have hfun := List.ofFn_injective hl
    apply Subtype.ext
    ext i
    have hi := congrFun hfun i
    by_cases hs : i ∈ s.1 <;> by_cases ht : i ∈ t.1 <;> simp_all
  · intro w
    let read : Fin (degree h) → DyckStep := fun i => w.1[i.val]'(by rw [word_length hh w]; exact i.isLt)
    have hread : List.ofFn read = w.1 := by
      apply List.ext_getElem
      · simpa [read] using (word_length hh w).symm
      · intro i hi hj
        simp [read]
    let s := Finset.univ.filter (fun i => read i = U)
    have hs : s.card = h := by
      change (Finset.univ.filter (fun i => read i = U)).card = h
      rw [← count_ofFn_eq,hread,w.2.1]
    refine ⟨⟨s,hs⟩, Subtype.ext ?_⟩
    change signList s = w.1
    rw [← hread]
    unfold signList
    congr 1
    funext i
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    cases hi : read i <;> simp

theorem card_words {h : ℕ} (hh : 1 ≤ h) :
    Nat.card (Words h) = (degree h).choose h := by
  rw [← Nat.card_congr (wordsEquiv h hh),Nat.card_eq_fintype_card,Fintype.card_finset_len,Fintype.card_fin]

theorem catalan_subidentity {h : ℕ} (hh : 2 ≤ h) :
    catalan h + (degree h).choose (h-2) = (degree h).choose h := by
  set d := degree h
  have hd : d = 2*h-1 := rfl
  have symm : d.choose (h-1) = d.choose h := by
    have hk : h ≤ d := by omega
    simpa [show d-h = h-1 by omega] using Nat.choose_symm hk
  have hc : (2*h).choose h = 2 * d.choose h := by
    have hc' := Nat.choose_succ_succ d (h-1)
    rw [show d.succ = 2*h by omega,show (h-1).succ = h by omega,symm] at hc'
    omega
  have hcat := succ_mul_catalan_eq_centralBinom h
  rw [Nat.centralBinom,hc] at hcat
  have hstep := Nat.choose_succ_right_eq d (h-2)
  rw [show h-2+1=h-1 by omega,show d-(h-2)=h+1 by omega,symm] at hstep
  apply Nat.eq_of_mul_eq_mul_left (show 0 < h+1 by omega)
  rw [Nat.mul_add,hcat,Nat.mul_comm (h+1) (d.choose (h-2)),← hstep]
  rw [Nat.mul_comm 2 (d.choose h),← Nat.mul_add,
    show 2+(h-1)=h+1 by omega,Nat.mul_comm]

def ineligibleEquiv (h : ℕ) :
    {w : Words h // Nonnegative w.1} ≃ ClaudeBallot.Ineligible h where
  toFun w := ⟨w.1.1,w.1.2.1,w.1.2.2,w.2⟩
  invFun w := ⟨⟨w.1,w.2.1,w.2.2.1⟩,w.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_eligible {h : ℕ} (hh : 2 ≤ h) :
    Nat.card (Eligible h) = (degree h).choose (h-2) := by
  classical
  let _ : Finite (Words h) := Finite.of_equiv _ (wordsEquiv h (by omega))
  have he := Nat.card_congr (Equiv.sumCompl (fun w : Words h => Nonnegative w.1))
  rw [Nat.card_sum,Nat.card_congr (ineligibleEquiv h),ClaudeBallot.card_ineligible (by omega),
    card_words (by omega)] at he
  change catalan h + Nat.card (Eligible h) = _ at he
  have hcat := catalan_subidentity hh
  omega

#print axioms card_eligible

end MathLab.GreedyBh
