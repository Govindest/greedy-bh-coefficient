module

public import Leading
public import Counts

@[expose] public section

/-! Covering estimates, uniform in the prefix and the suffix cutoff. -/

namespace MathLab.GreedyBh
open Finset DyckStep
open scoped BigOperators

noncomputable def positives (h n : ℕ) : Finset ℕ := (stage h n).marks.erase 0

theorem pos_card (h n : ℕ) : (positives h n).card = n := by
  unfold positives
  have hg := Finset.card_erase_add_one (stage h n).zero_mem
  rw [prefix_card] at hg
  omega

theorem positives_subset {h r n : ℕ} (hr : r ≤ n) : positives h r ⊆ positives h n := by
  unfold positives
  apply Finset.erase_subset_erase
  rw [prefix_marks,prefix_marks]
  exact Finset.image_subset_image (Finset.range_mono (by omega))

theorem positives_le {h n a : ℕ} (ha : a ∈ positives h n) : a ≤ greedy h n :=
  (stage h n).le_last _ (Finset.mem_of_mem_erase ha)

@[instance_reducible] noncomputable def eligibleFintype (h : ℕ) (hh : 2 ≤ h) : Fintype (Eligible h) := by
  let _ : Finite (Words h) := Finite.of_equiv _ (wordsEquiv h (by omega))
  exact Fintype.ofFinite _

theorem sum_nodup_cast (S : Multiset ℕ) (hs : S.Nodup) :
    (∑ x ∈ S.toFinset, (x : ℤ)) = (S.sum : ℤ) := by
  rw [← Nat.cast_sum]
  congr 1
  change (S.dedup.map id).sum = S.sum
  rw [Multiset.dedup_eq_self.mpr hs,Multiset.map_id]

theorem recover_leading {h n x : ℕ} (hh : 3 ≤ h) (M P : Multiset ℕ)
    (hM : M.card+1=h) (hP : P.card=h)
    (hmM : ∀ a ∈ M, a ∈ (stage h n).marks ∧ a < x)
    (hmP : ∀ a ∈ P, a ∈ (stage h n).marks ∧ a < x)
    (hval : x+M.sum=P.sum) (hfull : (support M P).card = degree h) :
    ∃ q : Leading h (positives h n),
      q.1.val = support M P ∧ value q = x ∧ ∀ a ∈ q.1.val, a < x := by
  classical
  have hcnt : (support M P).card = M.card+P.card := by rw [hfull,hP]; unfold degree; omega
  obtain ⟨hnodup,hzero⟩ := full_support hcnt
  obtain ⟨hMn,hPn,hdis⟩ := Multiset.nodup_add.mp hnodup
  let S : MarkSets h (positives h n) := ⟨support M P,Finset.mem_powersetCard.mpr
    ⟨by
      intro a ha
      obtain ⟨hne,haM|haP⟩ := support_mem.mp ha
      · exact Finset.mem_erase.mpr ⟨hne,(hmM a haM).1⟩
      · exact Finset.mem_erase.mpr ⟨hne,(hmP a haP).1⟩,hfull⟩⟩
  have posSub : P.toFinset ⊆ S.val := by
    intro a ha
    have ha' := Multiset.mem_toFinset.mp ha
    apply support_mem.mpr
    refine ⟨?_,Or.inr ha'⟩
    rintro rfl
    exact hzero (Multiset.mem_add.mpr (Or.inr ha'))
  have hcard : P.toFinset.card = h := by rw [Multiset.toFinset_card_of_nodup hPn,hP]
  have negComp : M.toFinset = S.val \ P.toFinset := by
    ext a
    constructor
    · intro ha
      have am := Multiset.mem_toFinset.mp ha
      apply Finset.mem_sdiff.mpr
      refine ⟨support_mem.mpr ⟨?_,Or.inl am⟩,?_⟩
      · rintro rfl; exact hzero (Multiset.mem_add.mpr (Or.inl am))
      · exact fun hp => (Multiset.disjoint_left.mp hdis) am (Multiset.mem_toFinset.mp hp)
    · intro ha
      obtain ⟨hs,hp⟩ := Finset.mem_sdiff.mp ha
      rcases (support_mem.mp hs).2 with hm | hm
      · exact Multiset.mem_toFinset.mpr hm
      · exact (hp (Multiset.mem_toFinset.mpr hm)).elim
  let w := partitionWord (show 1 ≤ h by omega) S P.toFinset posSub hcard
  have hs : score S w = (x : ℤ) := by
    rw [partitionScore _ _ _ _ _ _ negComp,sum_nodup_cast _ hPn,sum_nodup_cast _ hMn]
    have h' : (x:ℤ)+M.sum=P.sum := by exact_mod_cast hval
    omega
  have hlt : ∀ a ∈ S.val, a < x := by
    intro a ha
    rcases (support_mem.mp ha).2 with hm | hm
    · exact (hmM a hm).2
    · exact (hmP a hm).2
  have hel : ¬Nonnegative w.val := by
    intro hn
    have he := nonnegative_score_le_last (by omega) S w hn
    rw [hs] at he
    have hl := hlt _ (nthMark_mem S ⟨degree h-1,by unfold degree; omega⟩)
    exact (not_le_of_gt hl) (by exact_mod_cast he)
  refine ⟨(S,⟨w,hel⟩),rfl,?_,hlt⟩
  simp [value,hs]

def useful {h n : ℕ} (cut : ℕ) (q : Leading h (positives h n)) : Prop :=
  cut < value q ∧ value q ≤ greedy h n ∧ ∀ a ∈ q.1.val, a < value q

noncomputable def counted (h : ℕ) (hh : 2 ≤ h) (n cut : ℕ) :
    Finset (Leading h (positives h n)) := by
  classical
  letI := eligibleFintype h hh
  exact univ.filter (useful cut)

theorem counted_mem {h : ℕ} (hh : 2 ≤ h) {n cut : ℕ} (q : Leading h (positives h n)) :
    q ∈ counted h hh n cut ↔ useful cut q := by
  classical
  simp [counted]

theorem cover_count (h : ℕ) (hh : 3 ≤ h) (n cut : ℕ) :
    greedy h n - cut ≤ (counted h (by omega) n cut).card + witnessError h n := by
  classical
  let main := (counted h (by omega) n cut).image value
  let small := smallValues h (stage h n).marks
  have hs : Finset.Ioc cut (greedy h n) ⊆ ((stage h n).marks ∪ small) ∪ main := by
    intro x hx
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hx
    by_cases hxA : x ∈ (stage h n).marks
    · exact mem_union_left _ (mem_union_left _ hxA)
    obtain ⟨r,hr,L,R,hL,hR,hmL,hmR,hval⟩ := chronological_witness hu hxA
    by_cases hsmall : (support L R).card < degree h
    · apply mem_union_left
      apply mem_union_right
      exact mem_smallValues L R hr hL hR
        (fun a ha => (hmL a ha).1) (fun a ha => (hmR a ha).1) hval hsmall
    · have hs := support_card_le L R
      have hd : 2*h-1 ≤ (support L R).card := by simpa [degree] using Nat.le_of_not_gt hsmall
      have hr1 : r = 1 := by omega
      subst r
      have hfull : (support L R).card = degree h := by unfold degree; omega
      rw [one_mul] at hval
      obtain ⟨q,_,hq,hlt⟩ := recover_leading hh L R hL hR hmL hmR hval hfull
      apply mem_union_right
      refine mem_image.mpr ⟨q,(counted_mem _ q).mpr ?_,hq⟩
      simpa [useful,hq] using And.intro hl (And.intro hu hlt)
  have hb := Finset.card_le_card hs
  rw [Nat.card_Ioc] at hb
  have hsmall := card_smallValues h (stage h n).marks (by rw [prefix_card]; omega)
  rw [prefix_card] at hsmall
  have hB : ((stage h n).marks ∪ small).card ≤ witnessError h n := by
    have hp := Nat.le_self_pow (by unfold degree; omega : degree h-1 ≠ 0) (n+1)
    unfold witnessError
    rw [Nat.add_mul,one_mul]
    have hu := Finset.card_union_le (stage h n).marks small
    rw [prefix_card] at hu
    change small.card ≤ _ at hsmall
    omega
  have hu := Finset.card_union_le ((stage h n).marks ∪ small) main
  have hm : main.card ≤ (counted h (by omega) n cut).card := Finset.card_image_le
  omega

theorem card_leading (h : ℕ) (hh : 2 ≤ h) (A : Finset ℕ) :
    letI := eligibleFintype h hh
    Fintype.card (Leading h A) = (A.card.choose (degree h)) * (degree h).choose (h-2) := by
  letI := eligibleFintype h hh
  rw [Fintype.card_prod,Fintype.card_coe,Finset.card_powersetCard,← Nat.card_eq_fintype_card,
    card_eligible hh]

theorem prefix_bound (h : ℕ) (hh : 3 ≤ h) (n : ℕ) :
    greedy h n ≤ ballotBound h n + witnessError h n := by
  classical
  have hc := cover_count h hh n 0
  rw [Nat.sub_zero] at hc
  have ht : (counted h (by omega) n 0).card ≤ ballotBound h n := by
    letI := eligibleFintype h (by omega)
    have hf : (counted h (by omega) n 0).card ≤ Fintype.card (Leading h (positives h n)) :=
      Finset.card_le_univ _
    simpa [card_leading h (by omega),pos_card,ballotBound,Nat.mul_comm] using hf
  omega

theorem ballot_mono (h : ℕ) : Monotone (ballotBound h) := by
  intro r n hr
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hr)

theorem suffix_bound (h : ℕ) (hh : 3 ≤ h) {r n : ℕ} (hr : r ≤ n) :
    greedy h n ≤ h * greedy h r + (ballotBound h n - ballotBound h r) + witnessError h n := by
  classical
  let h₂ : 2 ≤ h := by omega
  letI := eligibleFintype h h₂
  let cut := h * greedy h r
  let E := (positives h r).powersetCard (degree h)
  let A := (positives h n).powersetCard (degree h)
  let L := A \ E
  have hsub : E ⊆ A := by
    intro S hS
    obtain ⟨hS₁,hS₂⟩ := Finset.mem_powersetCard.mp hS
    exact Finset.mem_powersetCard.mpr ⟨hS₁.trans (positives_subset hr),hS₂⟩
  let C := counted h h₂ n cut
  have hlate (q : ↥C) : q.val.1.val ∈ L := by
    refine Finset.mem_sdiff.mpr ⟨q.val.1.property,?_⟩
    intro he
    have hs := (Finset.mem_powersetCard.mp he).1
    have hv := score_le_mul (by omega) q.val.1 q.val.2.val
      (fun a ha => positives_le (hs ha))
    have hl := ((counted_mem h₂ q.val).mp q.property).1
    change cut < (score q.val.1 q.val.2.val).toNat at hl
    have hv' : score q.val.1 q.val.2.val ≤ (cut:ℤ) := by
      simpa [cut,Nat.cast_mul] using hv
    omega
  let f (q : ↥C) : ↥L × Eligible h := (⟨q.val.1.val,hlate q⟩,q.val.2)
  have hfi : Function.Injective f := by
    intro q₁ q₂ he
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun p : ↥L × Eligible h => p.1.val) he
    · exact congrArg (fun p : ↥L × Eligible h => p.2) he
  have hc := Fintype.card_le_of_injective f hfi
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_coe,← Nat.card_eq_fintype_card,
    card_eligible h₂] at hc
  have hL : L.card = n.choose (degree h) - r.choose (degree h) := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp [A,E,pos_card]
  rw [hL,Nat.sub_mul,mul_comm (n.choose _),mul_comm (r.choose _)] at hc
  change C.card ≤ ballotBound h n - ballotBound h r at hc
  have hv := cover_count h hh n cut
  change greedy h n - cut ≤ C.card + witnessError h n at hv
  omega

#print axioms cover_count
#print axioms prefix_bound

end MathLab.GreedyBh
