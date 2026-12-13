import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card
import TetraStereo.KernelOnly

/-! # Weighted scores for binary perfect codes

Covering radius at most t and minimum distance at least 2t+1 imply
that every odd integer weight vector has a codeword with score at least
r-2t, where r is the number of coordinates. A nearby codeword and a
second codeword at distance exactly 2t+1 cancel on their differing
positions and both agree with the preferred signs elsewhere. The parity
of each score lifts the average bound by one.
-/

namespace TetraStereo.Combinatorics.ContactPerfect

open Finset

variable {I : Type*} [Fintype I] {C : Set (I → Bool)} {t : ℕ}

def diff (x y : I → Bool) : Finset I := univ.filter (fun i => x i ≠ y i)

theorem mem_diff {x y : I → Bool} {i : I} : i ∈ diff x y ↔ x i ≠ y i := by
  simp [diff]

def Covers (C : Set (I → Bool)) (t : ℕ) : Prop :=
  ∀ y, ∃ c ∈ C, (diff c y).card ≤ t

def Separated (C : Set (I → Bool)) (t : ℕ) : Prop :=
  ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 * t + 1 ≤ (diff c d).card

def polarity (b : Bool) : ℤ := if b then -1 else 1

def score (a : I → ℤ) (c : I → Bool) : ℤ := ∑ i, polarity (c i) * a i

private theorem triangle [DecidableEq I] (c d y : I → Bool) :
    diff c d ⊆ diff c y ∪ diff d y := by
  intro i hi
  apply mem_union.mpr
  by_cases same : c i = y i
  · exact Or.inr (mem_diff.mpr (fun eq => mem_diff.mp hi (same.trans eq.symm)))
  · exact Or.inl (mem_diff.mpr same)

private theorem flip_set [DecidableEq I] (c : I → Bool) (U : Finset I) :
    ∃ z, diff c z = U := by
  refine ⟨fun i => if i ∈ U then !c i else c i, ?_⟩
  ext i
  rw [mem_diff]
  by_cases hi : i ∈ U <;> cases e : c i <;> simp [hi]

/-- Any prescribed set of at most t+1 coordinates is contained in
the difference set of c and another codeword at distance 2t+1. -/
theorem extend (cover : Covers C t) (sep : Separated C t) (room : t + 1 ≤ Fintype.card I)
    {c : I → Bool} (hc : c ∈ C) (T : Finset I) (small : T.card ≤ t + 1) :
    ∃ d ∈ C, T ⊆ diff c d ∧ (diff c d).card = 2 * t + 1 := by
  classical
  obtain ⟨U, sub, _, size⟩ := exists_subsuperset_card_eq (subset_univ T) small
    (show t + 1 ≤ (univ : Finset I).card by simpa using room)
  obtain ⟨z, hz⟩ := flip_set c U
  obtain ⟨d, hd, near⟩ := cover z
  have ne : c ≠ d := by
    intro eq
    subst d
    rw [hz, size] at near
    omega
  have far := sep c hc d hd ne
  have incl := triangle c d z
  rw [hz] at incl
  have bound := card_union_le U (diff d z)
  have eq := eq_of_subset_of_card_le incl (by omega)
  refine ⟨d, hd, ?_, ?_⟩
  · rw [eq]
    exact sub.trans subset_union_left
  · have := card_le_card incl
    omega

/-- Each signed odd summand contributes one modulo two. -/
theorem score_parity (a : I → ℤ) (odd : ∀ i, Odd (a i)) (c : I → Bool) :
    score a c % 2 = (Fintype.card I : ℤ) % 2 := by
  classical
  have aux (S : Finset I) : (∑ i ∈ S, polarity (c i) * a i) % 2 = (S.card : ℤ) % 2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S fresh ih =>
      obtain ⟨k, hk⟩ := odd i
      rw [sum_insert fresh, card_insert_of_notMem fresh, polarity]
      split <;> omega
  simpa only [score, card_univ] using aux univ

/-- On a coordinate outside the difference set, both words align with the
preferred sign. Inside that set their contributions cancel exactly. -/
theorem combined_score (a : I → ℤ) (c d : I → Bool)
    (align : ∀ i, i ∉ diff c d → 1 ≤ polarity (c i) * a i) :
    2 * ((Fintype.card I : ℤ) - (diff c d).card) ≤ score a c + score a d := by
  classical
  let S := diff c d
  let pair := fun i => polarity (c i) * a i + polarity (d i) * a i
  have cancel : (∑ i ∈ S, pair i) = 0 := by
    apply sum_eq_zero
    intro i hi
    have ne := mem_diff.mp (show i ∈ diff c d from hi)
    unfold pair polarity
    cases e : c i <;> cases h : d i <;> simp_all only [Bool.false_eq_true, if_false,
      if_true, one_mul, neg_one_mul, add_neg_cancel, neg_add_cancel, ne_eq, not_true_eq_false]
  have agree (i : I) (hi : i ∈ Sᶜ) : (2 : ℤ) ≤ pair i := by
    have out : i ∉ diff c d := mem_compl.mp hi
    have eq : c i = d i := by_contra fun ne => out (mem_diff.mpr ne)
    have good := align i out
    unfold pair
    rw [← eq]
    omega
  have bound := sum_le_sum agree
  rw [sum_const, nsmul_eq_mul] at bound
  have split := sum_add_sum_compl S pair
  rw [cancel, zero_add] at split
  have size := card_compl_add_card S
  change 2 * ((Fintype.card I : ℤ) - S.card) ≤ score a c + score a d
  have val : (∑ i, pair i) = score a c + score a d := sum_add_distrib
  omega

/-- For arbitrary signed odd integer weights, a codeword reaches r-2t.
The sign pattern is selected from the weights themselves. -/
theorem perfect_odd (cover : Covers C t) (sep : Separated C t) (room : t + 1 ≤ Fintype.card I)
    (a : I → ℤ) (odd : ∀ i, Odd (a i)) :
    ∃ c ∈ C, (Fintype.card I : ℤ) - 2 * t ≤ score a c := by
  let y := fun i => decide (a i < 0)
  obtain ⟨c, hc, near⟩ := cover y
  obtain ⟨d, hd, sub, size⟩ := extend cover sep room hc (diff c y) (by omega)
  have both := combined_score a c d (by
    intro i out
    have eq : c i = y i := by_contra fun ne => out (sub (mem_diff.mpr ne))
    obtain ⟨k, hk⟩ := odd i
    rw [eq, polarity]
    by_cases neg : a i < 0
    · rw [if_pos (show y i = true by simp [y, neg])]
      omega
    · rw [if_neg (show ¬y i = true by simp [y, neg])]
      omega)
  have pc := score_parity a odd c
  have pd := score_parity a odd d
  by_cases enough : (Fintype.card I : ℤ) - 2 * t ≤ score a c
  · exact ⟨c, hc, enough⟩
  · exact ⟨d, hd, by omega⟩

/-- The equivalent form with arbitrary target signs and nonnegative
extra multiplicities. True denotes a negative sign. -/
theorem perfect_weighted (cover : Covers C t) (sep : Separated C t)
    (room : t + 1 ≤ Fintype.card I) (y : I → Bool) (w : I → ℕ) :
    ∃ c ∈ C, (Fintype.card I : ℤ) - 2 * t ≤
      ∑ i, if c i = y i then (1 + 2 * (w i : ℤ)) else -(1 + 2 * (w i : ℤ)) := by
  let a := fun i => polarity (y i) * (1 + 2 * (w i : ℤ))
  have odd (i : I) : Odd (a i) := by
    unfold a polarity
    split
    · exact ⟨-(w i : ℤ) - 1, by omega⟩
    · exact ⟨w i, by omega⟩
  obtain ⟨c, hc, le⟩ := perfect_odd cover sep room a odd
  refine ⟨c, hc, le.trans (le_of_eq ?_)⟩
  unfold score
  apply sum_congr rfl
  intro i _
  unfold a polarity
  cases c i <;> cases y i <;> simp

/-- On unit weights the score is r minus twice the Hamming distance. -/
theorem unit_score (c y : I → Bool) :
    score (fun i => polarity (y i)) c =
      (Fintype.card I : ℤ) - 2 * (diff c y).card := by
  classical
  calc
    _ = ∑ i, ((1 : ℤ) - if c i ≠ y i then 2 else 0) := by
      apply sum_congr rfl
      intro i _
      change polarity (c i) * polarity (y i) = _
      cases c i <;> cases y i <;> simp [polarity]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter]
      simp [diff, mul_comm]

/-- The lower bound is attained by unit weights. Flip exactly t positions
of one codeword, so all other codewords are at distance at least t+1. -/
theorem perfect_sharp (cover : Covers C t) (sep : Separated C t)
    (room : t + 1 ≤ Fintype.card I) :
    ∃ y : I → Bool, (∃ c ∈ C, score (fun i => polarity (y i)) c =
        (Fintype.card I : ℤ) - 2 * t) ∧
      ∀ d ∈ C, score (fun i => polarity (y i)) d ≤ (Fintype.card I : ℤ) - 2 * t := by
  classical
  obtain ⟨c, hc, _⟩ := cover (fun _ => false)
  obtain ⟨U, _, size⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := t)
    (by rw [card_univ]; omega)
  obtain ⟨y, eq⟩ := flip_set c U
  refine ⟨y, ⟨c, hc, by rw [unit_score, eq, size]⟩, ?_⟩
  intro d hd
  rw [unit_score]
  by_cases same : c = d
  · rw [← same, eq, size]
  · have far := sep c hc d hd same
    have le := (card_le_card (triangle c d y)).trans (card_union_le _ _)
    rw [eq, size] at le
    omega

assert_kernel_only TetraStereo.Combinatorics.ContactPerfect.mem_diff
assert_kernel_only TetraStereo.Combinatorics.ContactPerfect.extend
assert_kernel_only TetraStereo.Combinatorics.ContactPerfect.score_parity
assert_kernel_only TetraStereo.Combinatorics.ContactPerfect.combined_score
assert_kernel_only TetraStereo.Combinatorics.ContactPerfect.perfect_odd
assert_kernel_only TetraStereo.Combinatorics.ContactPerfect.perfect_weighted
assert_kernel_only TetraStereo.Combinatorics.ContactPerfect.unit_score
assert_kernel_only TetraStereo.Combinatorics.ContactPerfect.perfect_sharp

end TetraStereo.Combinatorics.ContactPerfect
