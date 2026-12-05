module

public import Rejection
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

@[expose] public section

/-! The nonnegative greedy \(B_h\) sequence and witnesses at time of rejection. -/

namespace MathLab.GreedyBh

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

theorem greedy_zero (h : ℕ) : greedy h 0 = 0 := rfl

theorem prefix_succ_marks (h n : ℕ) :
    (stage h (n+1)).marks = insert (greedy h (n+1)) (stage h n).marks := rfl

theorem greedy_succ_gt (h n : ℕ) : greedy h n < greedy h (n+1) := by
  classical
  exact (Nat.find_spec (exists_next (stage h n))).1

theorem greedy_strictMono (h : ℕ) : StrictMono (greedy h) :=
  strictMono_nat_of_lt_succ (greedy_succ_gt h)

theorem prefix_marks (h n : ℕ) :
    (stage h n).marks = (Finset.range (n+1)).image (greedy h) := by
  induction n with
  | zero => simp [stage, initial, greedy_zero]
  | succ n ih => rw [prefix_succ_marks, ih, Finset.range_add_one (n := n+1), Finset.image_insert]

theorem prefix_card (h n : ℕ) : (stage h n).marks.card = n+1 := by
  rw [prefix_marks, Finset.card_image_of_injective _ (greedy_strictMono h).injective,
    Finset.card_range]

theorem rejected_in_gap {h n x : ℕ} (hlo : greedy h n < x) (hhi : x < greedy h (n+1)) :
    ¬ IsBh h (insert x (stage h n).marks : Finset ℕ) := by
  classical
  intro hvalid
  have hh := Nat.find_min' (exists_next (stage h n)) ⟨hlo,hvalid⟩
  exact (not_le_of_gt hhi) hh

theorem chronological_witness {h n x : ℕ} (hx : x ≤ greedy h n)
    (hn : x ∉ (stage h n).marks) :
    ∃ r : ℕ, 0 < r ∧ ∃ L R : Multiset ℕ, L.card + r = h ∧ R.card = h ∧
      (∀ u ∈ L, u ∈ (stage h n).marks ∧ u < x) ∧
      (∀ v ∈ R, v ∈ (stage h n).marks ∧ v < x) ∧ r*x + L.sum = R.sum := by
  induction n with
  | zero =>
    have he : x = 0 := by simpa [greedy_zero] using hx
    subst x
    exact (hn (stage h 0).zero_mem).elim
  | succ n ih =>
    have hn0 : x ∉ (stage h n).marks := fun hh =>
      hn (by rw [prefix_succ_marks]; exact Finset.mem_insert_of_mem hh)
    have lift (a : ℕ) (ha : a ∈ (stage h n).marks ∧ a < x) :
        a ∈ (stage h (n+1)).marks ∧ a < x := by
      rw [prefix_succ_marks]
      exact ⟨Finset.mem_insert_of_mem ha.1,ha.2⟩
    by_cases hlow : x ≤ greedy h n
    · obtain ⟨r,hr,L,R,hLc,hRc,hL,hR,heq⟩ := ih hlow hn0
      exact ⟨r,hr,L,R,hLc,hRc,fun u hu => lift _ (hL u hu),
        fun v hv => lift _ (hR v hv),heq⟩
    · have hlt : x < greedy h (n+1) := by
        refine lt_of_le_of_ne hx ?_
        intro he
        exact hn (he ▸ (stage h (n+1)).last_mem)
      have hbad := rejected_in_gap (by omega : greedy h n < x) hlt
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm] at hbad
      obtain ⟨r,hr,L,R,hLc,hRc,hL,hR,heq⟩ :=
        rejection_witness (stage h n).zero_mem (stage h n).bh hbad
      have early (a : ℕ) (ha : a ∈ (stage h n).marks) : a < x :=
        lt_of_le_of_lt ((stage h n).le_last _ ha) (by omega : greedy h n < x)
      exact ⟨r,hr,L,R,hLc,hRc,fun u hu => lift _ ⟨hL u hu,early _ (hL u hu)⟩,
        fun v hv => lift _ ⟨hR v hv,early _ (hR v hv)⟩,heq⟩

#print axioms chronological_witness

end MathLab.GreedyBh
