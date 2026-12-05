module

public import Cover

@[expose] public section

/-! The slots excluded by separation between the first quarter and last half. -/

namespace MathLab.GreedyBh

open Finset DyckStep
open scoped BigOperators

noncomputable def early (h n : ℕ) := positives h (n/4)
noncomputable def late (h n : ℕ) := positives h n \ positives h (n/2)

abbrev BoxSource (h n : ℕ) :=
  ↥((early h n).powersetCard h) × (Σ L : ↥((late h n).powersetCard (h-1)), ↥L.val)

theorem late_gt {h n a : ℕ} (ha : a ∈ late h n) : greedy h (n/2) < a := by
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_sdiff.mp ha
  simp only [positives,Finset.mem_erase,prefix_marks,Finset.mem_image,
    Finset.mem_range] at ha₁ ha₂
  obtain ⟨ha₀,j,hj,hja⟩ := ha₁
  have hj' : n/2 < j := by
    by_contra! hn
    exact ha₂ ⟨ha₀,j,by omega,hja⟩
  rw [← hja]
  exact greedy_strictMono h hj'

theorem box_slot {h n : ℕ} (hh : 3 ≤ h)
    (hsep : (h-1) * greedy h (n/4) < greedy h (n/2))
    (b : BoxSource h n) :
    ∃ q : Leading h (positives h n),
      q.1.val = b.1.val ∪ b.2.1.val ∧ ¬useful 0 q ∧
      ∀ i : Fin (degree h), nthMark q.1 i ∈ b.2.1.val →
        (q.2.1.val[i.val]?.getD D = U ↔ nthMark q.1 i = b.2.2.val) := by
  classical
  let E := b.1.val
  let L := b.2.1.val
  obtain ⟨hEs,hEc⟩ := Finset.mem_powersetCard.mp b.1.property
  obtain ⟨hLs,hLc⟩ := Finset.mem_powersetCard.mp b.2.1.property
  have hearlier : early h n ⊆ positives h (n/2) := positives_subset (by omega)
  have hdj : Disjoint E L := Finset.disjoint_left.mpr fun a he hl =>
    (Finset.mem_sdiff.mp (hLs hl)).2 (hearlier (hEs he))
  have heL (e l : ℕ) (he : e ∈ E) (hl : l ∈ L) : e < l :=
    (positives_le (hearlier (hEs he))).trans_lt (late_gt (hLs hl))
  have he : E.Nonempty := Finset.card_pos.mp (by change 0 < b.1.val.card; omega)
  let e := E.min' he
  let l := b.2.2.val
  have hem : e ∈ E := Finset.min'_mem _ _
  have hlm : l ∈ L := b.2.2.property
  have hel : e < l := heL e l hem hlm
  have hln : l ∉ E := fun hlE => (Finset.disjoint_left.mp hdj) hlE hlm
  let S : MarkSets h (positives h n) := ⟨E ∪ L,Finset.mem_powersetCard.mpr
    ⟨Finset.union_subset
      (hEs.trans (positives_subset (by omega))) (fun a ha => (Finset.mem_sdiff.mp (hLs ha)).1),
      by rw [Finset.card_union_of_disjoint hdj]; change b.1.val.card+b.2.1.val.card=_;
         rw [hEc,hLc]; unfold degree; omega⟩⟩
  let P := insert l (E.erase e)
  have hP : P ⊆ S.val := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_union_right _ hlm
    · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase ha)
  have hPc : P.card = h := by
    rw [Finset.card_insert_of_notMem (fun h => hln (Finset.mem_of_mem_erase h))]
    have hc := Finset.card_erase_add_one hem
    exact hc.trans hEc
  let i : Fin (degree h) := ⟨0,by unfold degree; omega⟩
  have him : nthMark S i = e := by
    have his := nthMark_mem S i
    obtain ⟨j,hj⟩ := nthMark_surj S (Finset.mem_union_left L hem)
    have hij : i ≤ j := Nat.zero_le j.val
    have hiel : nthMark S i ≤ e := hj ▸ (nthMark S).monotone hij
    have heil : e ≤ nthMark S i := by
      rcases Finset.mem_union.mp his with hi | hi
      · exact Finset.min'_le E _ hi
      · exact (heL _ _ hem hi).le
    exact hiel.antisymm heil
  have hmin : nthMark S i ∉ P := by
    rw [him]
    simpa [P,ne_of_lt hel]
  let w := partitionWord (by omega) S P hP hPc
  let q : Leading h (positives h n) :=
    (S,⟨w,partition_eligible_of_min (by omega) S P hP hPc hmin⟩)
  refine ⟨q,rfl,?_,?_⟩
  swap
  · intro i hi
    change (w.val[i.val]?.getD D = U ↔ nthMark S i = l)
    rw [partition_step]
    constructor
    · intro hp
      rcases Finset.mem_insert.mp hp with he | he
      · exact he
      · exact ((Finset.disjoint_left.mp hdj) (Finset.mem_of_mem_erase he) hi).elim
    · intro he
      exact Finset.mem_insert.mpr (Or.inl he)
  let Q := S.val \ P
  have hpc : (E.erase e).card = h-1 := by
    have hc := Finset.card_erase_add_one hem
    change b.1.val.card = h at hEc
    change E.card = h at hEc
    omega
  have hsumE : (∑ x ∈ E.erase e, (x:ℤ)) ≤ ((h-1 : ℕ):ℤ) * greedy h (n/4) := by
    have hc := Finset.sum_le_card_nsmul (s := E.erase e) (f := fun x => (x:ℤ))
      (greedy h (n/4):ℤ) (fun a ha => by
        exact_mod_cast positives_le (hEs (Finset.mem_of_mem_erase ha)))
    simpa [hpc,nsmul_eq_mul] using hc
  have hMore : (L.erase l).Nonempty := by
    have hc := Finset.card_erase_add_one hlm
    change L.card = h-1 at hLc
    exact Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hMore
  obtain ⟨han,hal⟩ := Finset.mem_erase.mp ha
  have ham : a ∈ Q := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hal,?_⟩
    intro haP
    rcases Finset.mem_insert.mp haP with heq | heq
    · exact han heq
    · exact (Finset.disjoint_left.mp hdj) (Finset.mem_of_mem_erase heq) hal
  have hsumQ : (a:ℤ) ≤ ∑ x ∈ Q, (x:ℤ) :=
    Finset.single_le_sum (f := fun x : ℕ => (x:ℤ)) (fun _ _ => Int.natCast_nonneg _) ham
  have hagt := late_gt (hLs hal)
  have hsep' : ((h-1 : ℕ):ℤ) * greedy h (n/4) < (greedy h (n/2):ℤ) := by
    exact_mod_cast hsep
  have hag : (greedy h (n/2):ℤ) < a := by exact_mod_cast hagt
  have hscore : score S w ≤ (l:ℤ) := by
    rw [partitionScore _ _ _ Q _ _ rfl,Finset.sum_insert (fun h => hln (Finset.mem_of_mem_erase h))]
    omega
  have hval : value q ≤ l := by
    change (score S w).toNat ≤ l
    omega
  exact fun hu => (not_lt_of_ge hval) (hu.2.2 l (Finset.mem_union_right _ hlm))

theorem box_bound (h : ℕ) (hh : 3 ≤ h) (n : ℕ)
    (hsep : (h-1) * greedy h (n/4) < greedy h (n/2)) :
    greedy h n + excludedBox h n ≤ ballotBound h n + witnessError h n := by
  classical
  let h₂ : 2 ≤ h := by omega
  letI := eligibleFintype h h₂
  let f (b : BoxSource h n) := Classical.choose (box_slot hh hsep b)
  have hf (b : BoxSource h n) := Classical.choose_spec (box_slot hh hsep b)
  have hfi : Function.Injective f := by
    intro b c he
    have hs : b.1.val ∪ b.2.1.val = c.1.val ∪ c.2.1.val :=
      (hf b).1.symm.trans ((congrArg (fun q : Leading h (positives h n) => q.1.val) he).trans (hf c).1)
    have hE (b : BoxSource h n) :
        (b.1.val ∪ b.2.1.val) ∩ positives h (n/2) = b.1.val := by
      ext x
      simp only [Finset.mem_inter,Finset.mem_union]
      obtain ⟨h₁,_⟩ := Finset.mem_powersetCard.mp b.1.property
      obtain ⟨h₂',_⟩ := Finset.mem_powersetCard.mp b.2.1.property
      constructor
      · rintro ⟨hx | hx,h⟩
        · exact hx
        · exact ((Finset.mem_sdiff.mp (h₂' hx)).2 h).elim
      · exact fun hx => ⟨Or.inl hx,positives_subset (by omega : n/4 ≤ n/2) (h₁ hx)⟩
    have hL (b : BoxSource h n) :
        (b.1.val ∪ b.2.1.val) \ positives h (n/2) = b.2.1.val := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_union]
      obtain ⟨h₁,_⟩ := Finset.mem_powersetCard.mp b.1.property
      obtain ⟨h₂',_⟩ := Finset.mem_powersetCard.mp b.2.1.property
      constructor
      · rintro ⟨hx | hx,h⟩
        · exact (h (positives_subset (by omega : n/4 ≤ n/2) (h₁ hx))).elim
        · exact hx
      · exact fun hx => ⟨Or.inr hx,(Finset.mem_sdiff.mp (h₂' hx)).2⟩
    have hearly : b.1 = c.1 := by
      apply Subtype.ext
      rw [← hE b,← hE c,hs]
    have hlate : b.2.1 = c.2.1 := by
      apply Subtype.ext
      rw [← hL b,← hL c,hs]
    have hm : b.2.2.val ∈ (f b).1.val := by
      rw [(hf b).1]
      exact Finset.mem_union_right _ b.2.2.property
    obtain ⟨i,hi⟩ := nthMark_surj (f b).1 hm
    have hib : nthMark (f b).1 i ∈ b.2.1.val := by
      rw [hi]
      exact b.2.2.property
    have hsign := ((hf b).2.2 i hib).2 hi
    have hic : nthMark (f c).1 i = b.2.2.val := he ▸ hi
    have hc : nthMark (f c).1 i ∈ c.2.1.val := by
      rw [hic,← hlate]
      exact b.2.2.property
    have hw : (f c).2.1.val[i.val]?.getD D = U := he ▸ hsign
    have hpos : b.2.2.val = c.2.2.val := hic.symm.trans (((hf c).2.2 i hc).1 hw)
    apply Prod.ext hearly
    apply Sigma.ext hlate
    exact (Subtype.heq_iff_coe_eq (fun x => by rw [hlate])).2 hpos
  let bad : Finset (Leading h (positives h n)) := univ.image f
  let C := counted h h₂ n 0
  have hbad : bad.card = excludedBox h n := by
    have hlate : (late h n).card = n-n/2 := by
      rw [late,Finset.card_sdiff_of_subset (positives_subset (by omega)),pos_card,pos_card]
    have hcount : Fintype.card (Σ L : ↥((late h n).powersetCard (h-1)), ↥L.val) =
        (n-n/2).choose (h-1) * (h-1) := by
      rw [Fintype.card_sigma]
      have hl (L : ↥((late h n).powersetCard (h-1))) : Fintype.card ↥L.val = h-1 := by
        rw [Fintype.card_coe]
        exact (Finset.mem_powersetCard.mp L.property).2
      simp only [hl,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
        Fintype.card_coe,Finset.card_powersetCard,hlate]
      rfl
    rw [Finset.card_image_of_injective _ hfi,Finset.card_univ,Fintype.card_prod,
      Fintype.card_coe,Finset.card_powersetCard,hcount]
    simp [early,pos_card,excludedBox,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
  have hdis : Disjoint C bad := by
    apply Finset.disjoint_left.mpr
    intro q hq hb
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    exact (hf b).2.1 ((counted_mem h₂ _).mp hq)
  have ht : (C ∪ bad).card ≤ Fintype.card (Leading h (positives h n)) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdis,hbad,card_leading h h₂,pos_card,
    mul_comm (n.choose _)] at ht
  change C.card + excludedBox h n ≤ ballotBound h n at ht
  have hv := cover_count h hh n 0
  change greedy h n - 0 ≤ C.card + witnessError h n at hv
  omega

#print axioms box_bound

end MathLab.GreedyBh
