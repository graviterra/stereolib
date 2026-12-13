import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import TetraStereo.KernelOnly

/-! # Bounding the weight of a restored binary check column

A backwards sequence of row additions computes simultaneous differences
along a short path. For a seven-row path problem only the alternating
pattern 1010 can raise the weight by two. Double counting chooses the
first and third rows so that this pattern is impossible on triples.
-/

namespace TetraStereo.Combinatorics.ContactPath

open Finset

variable {I J : Type*}

def Change (F : (I → Bool) → I → Bool) : Prop :=
  Function.Bijective F ∧ ∀ x y, F (fun i => x i ^^ y i) = fun i => F x i ^^ F y i

private theorem combine {F G : (I → Bool) → I → Bool} (hf : Change F) (hg : Change G) :
    Change (F ∘ G) := by
  refine ⟨hf.1.comp hg.1, fun x y => ?_⟩
  simp only [Function.comp_apply, hg.2, hf.2]

def total : List (I → Bool) → I → Bool
  | [] => fun _ => false
  | x :: xs => fun i => x i ^^ total xs i

/-- Every subset sum of columns vanishes exactly when the corresponding
sum of transformed columns vanishes. Repeated columns are allowed. -/
theorem preserves_checks {F : (I → Bool) → I → Bool} (hf : Change F)
    (xs : List (I → Bool)) :
    total (xs.map F) = (fun _ => false) ↔ total xs = (fun _ => false) := by
  have zero : F (fun _ => false) = (fun _ => false) := by
    simpa using hf.2 (fun _ => false) (fun _ => false)
  have map : total (xs.map F) = F (total xs) := by
    induction xs with
    | nil => exact zero.symm
    | cons x xs ih => simp only [List.map_cons, total, ih, hf.2]
  rw [map, ← zero, hf.1.1.eq_iff, zero]

variable [DecidableEq I]

def shear (a b : I) (x : I → Bool) : I → Bool :=
  fun i => if i = b then x b ^^ x a else x i

private theorem shear_change {a b : I} (ab : a ≠ b) : Change (shear a b) := by
  have inv : Function.Involutive (shear a b) := by
    intro x
    funext i
    by_cases h : i = b <;> simp [shear, h, ab]
  refine ⟨inv.bijective, fun x y => ?_⟩
  funext i
  by_cases h : i = b <;> simp [shear, h, Bool.xor_left_comm, Bool.xor_comm]

variable [Fintype I]

def supp (x : I → Bool) := univ.filter fun i => x i = true

def weight (x : I → Bool) := (supp x).card

private def bit (x : Bool) : ℕ := if x then 1 else 0

private theorem shear_weight (a b : I) (x : I → Bool) :
    weight (shear a b x) + bit (x b) = weight x + bit (x b ^^ x a) := by
  have split (y : I → Bool) :
      weight y = (∑ i ∈ univ.erase b, bit (y i)) + bit (y b) := by
    rw [sum_erase_add _ _ (mem_univ b)]
    exact card_filter _ _
  have same : (∑ i ∈ univ.erase b, bit (shear a b x i)) =
      ∑ i ∈ univ.erase b, bit (x i) := by
    refine sum_congr rfl (fun i hi => ?_)
    simp [shear, (mem_erase.mp hi).1]
  rw [split, split x, same, show shear a b x b = (x b ^^ x a) by simp [shear]]
  omega

private theorem three_weight {a b c : I} (ac : a ≠ c) (bc : b ≠ c) (x : I → Bool) :
    weight ((shear a b ∘ shear b c) x) + bit (x b) + bit (x c) =
      weight x + bit (x b ^^ x a) + bit (x c ^^ x b) := by
  have h := shear_weight a b (shear b c x)
  rw [show shear b c x a = x a from if_neg ac, show shear b c x b = x b from if_neg bc] at h
  have := shear_weight b c x
  simp only [Function.comp_apply]
  omega

private theorem four_weight {a b c d : I} (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) (x : I → Bool) :
    weight (((shear a b ∘ shear b c) ∘ shear c d) x) + bit (x b) + bit (x c) + bit (x d) =
      weight x + bit (x b ^^ x a) + bit (x c ^^ x b) + bit (x d ^^ x c) := by
  have h := three_weight ac bc (shear c d x)
  rw [show shear c d x a = x a from if_neg ad, show shear c d x b = x b from if_neg bd,
    show shear c d x c = x c from if_neg cd] at h
  have := shear_weight c d x
  simp only [Function.comp_apply] at h ⊢
  omega

private theorem short_gain : ∀ a b c : Bool,
    bit (b ^^ a) + bit (c ^^ b) ≤ bit b + bit c + 1 := by decide

private theorem long_gain : ∀ a b c d : Bool,
    bit (b ^^ a) + bit (c ^^ b) + bit (d ^^ c) ≤ bit b + bit c + bit d + 1 ∨
      (a = true ∧ b = false ∧ c = true ∧ d = false) := by decide

omit [DecidableEq I] [Fintype I] in
private theorem more {S T : Finset I} (lt : T.card < S.card) : ∃ i ∈ S, i ∉ T :=
  not_subset.mp fun h => lt.not_ge (card_le_card h)

variable [Fintype J]

private def pairs (x : I → Bool) :=
  if weight x = 3 then (supp x).powersetCard 2 else ∅

/-- At most twelve triples record at most 36 pair incidences. If each of
the 21 pairs occurred twice there would be at least 42 incidences. -/
private theorem rare_pair (m : J → I → Bool) (size : Fintype.card J ≤ 12)
    (s : Finset I) (hs : s.card = 7) :
    ∃ p ∈ s.powersetCard 2, (univ.filter fun j => p ∈ pairs (m j)).card ≤ 1 := by
  let P := s.powersetCard 2
  have hp : P.card = 21 := by unfold P; rw [card_powersetCard, hs]; decide
  by_contra bad
  have bad' (p : Finset I) (h : p ∈ P) : 2 ≤ (univ.filter fun j => p ∈ pairs (m j)).card :=
    Nat.lt_of_not_ge (fun he => bad ⟨p,h,he⟩)
  have h : 42 ≤ Fintype.card J * 3 := calc
    42 = ∑ _p ∈ P, 2 := by simp [hp]
    _ ≤ ∑ p ∈ P, (univ.filter fun j => p ∈ pairs (m j)).card :=
      sum_le_sum fun p h => bad' p h
    _ = ∑ j, (P.filter fun p => p ∈ pairs (m j)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _j : J, 3 := by
      refine sum_le_sum fun j _ => ?_
      apply le_trans (card_le_card (show (P.filter fun p => p ∈ pairs (m j)) ⊆
        pairs (m j) from fun p h => (mem_filter.mp h).2))
      unfold pairs
      split
      · next h => rw [card_powersetCard, show (supp (m j)).card = 3 from h]; decide
      · simp
    _ = _ := by simp
  omega

private theorem safe_triple (m : J → I → Bool) (size : Fintype.card J ≤ 12)
    (rows : Fintype.card I = 7) :
    ∃ a b c : I, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ j, weight (m j) = 3 → m j a = true → m j c = true → m j b = true := by
  obtain ⟨p, hp, hr⟩ := rare_pair m size univ (by simpa using rows)
  obtain ⟨a,c,ac,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
  have in_pair (j : J) (w : weight (m j) = 3) (a' : m j a = true) (c' : m j c = true) :
      {a,c} ∈ pairs (m j) := by
    rw [pairs, if_pos w, mem_powersetCard]
    exact ⟨by simp [insert_subset_iff, supp, a', c'], (mem_powersetCard.mp hp).2⟩
  by_cases ex : ∃ j, ({a,c} : Finset I) ∈ pairs (m j)
  · obtain ⟨j,hj⟩ := ex
    have w : weight (m j) = 3 := by
      by_contra h
      simp [pairs, h] at hj
    obtain ⟨b,hb,hb'⟩ := more (S := supp (m j)) (T := {a,c})
      (card_le_two.trans_lt (show 2 < (supp (m j)).card by change 2 < weight (m j); omega))
    simp only [mem_insert, mem_singleton, not_or] at hb'
    refine ⟨a,b,c, (Ne.symm hb'.1), ac, hb'.2, fun k wk ak ck => ?_⟩
    have eq := card_le_one.mp hr k (mem_filter.mpr ⟨mem_univ _, in_pair k wk ak ck⟩)
      j (mem_filter.mpr ⟨mem_univ _, hj⟩)
    subst k
    exact (mem_filter.mp hb).2
  · obtain ⟨b,_,hb⟩ := more (S := univ) (T := {a,c})
      (card_le_two.trans_lt (by simp [rows]))
    simp only [mem_insert, mem_singleton, not_or] at hb
    exact ⟨a,b,c,(Ne.symm hb.1),ac,hb.2,fun k wk ak ck =>
      (ex ⟨k,in_pair k wk ak ck⟩).elim⟩

/-- On at most seven rows, one arbitrary restored column and at most twelve
columns of weight at most three simultaneously have weight at most four
after a single invertible binary linear change of rows. -/
theorem restore (m : J → I → Bool) (v : I → Bool)
    (rows : Fintype.card I ≤ 7) (size : Fintype.card J ≤ 12)
    (old : ∀ j, weight (m j) ≤ 3) :
    ∃ F, Change F ∧ weight (F v) ≤ 4 ∧ ∀ j, weight (F (m j)) ≤ 4 := by
  have bound : weight v ≤ Fintype.card I := card_le_univ _
  by_cases easy : weight v ≤ 4
  · exact ⟨id, ⟨Function.bijective_id, fun _ _ => rfl⟩, easy,
      fun j => (old j).trans (by decide)⟩
  have big : 4 < (supp v).card := Nat.lt_of_not_ge easy
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (supp v).card by omega)
  obtain ⟨b,hb,ba⟩ := more (S := supp v) (T := {a}) (by rw [card_singleton]; omega)
  have va := (mem_filter.mp ha).2
  have vb := (mem_filter.mp hb).2
  have ab := (ne_of_mem_of_not_mem (mem_singleton_self a) ba)
  by_cases five : weight v = 5
  · refine ⟨shear a b, shear_change ab, ?_, fun j => ?_⟩
    · have h := shear_weight a b v
      simp [va,vb,bit] at h
      omega
    · have h := shear_weight a b (m j)
      have h1 : bit (m j b ^^ m j a) ≤ 1 := by unfold bit; split <;> decide
      have := old j
      omega
  obtain ⟨c,hc,hc'⟩ := more (S := supp v) (T := {a,b}) (card_le_two.trans_lt (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hc'
  have vc := (mem_filter.mp hc).2
  by_cases six : weight v = 6
  · refine ⟨shear a b ∘ shear b c, combine (shear_change ab) (shear_change (Ne.symm hc'.2)),
      ?_, fun j => ?_⟩
    · have h := three_weight (Ne.symm hc'.1) (Ne.symm hc'.2) v
      simp only [va,vb,bit] at h
      simp only [vc, Bool.xor_self, if_true, Bool.false_eq_true, if_false] at h
      omega
    · have h := three_weight (Ne.symm hc'.1) (Ne.symm hc'.2) (m j)
      have g := short_gain (m j a) (m j b) (m j c)
      have := old j
      omega
  have seven : Fintype.card I = 7 := by omega
  have allv (i : I) : v i = true := by
    have full : supp v = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ]
      change Fintype.card I ≤ weight v
      omega)
    exact (mem_filter.mp (show i ∈ supp v by rw [full]; exact mem_univ _)).2
  obtain ⟨u,w,y,uw,uy,wy,safe⟩ := safe_triple m size seven
  obtain ⟨z,_,hz⟩ := more (S := univ) (T := {u,w,y}) (card_le_three.trans_lt (by simp [seven]))
  simp only [mem_insert, mem_singleton, not_or] at hz
  have formula := four_weight uy wy (Ne.symm hz.1) (Ne.symm hz.2.1) (Ne.symm hz.2.2)
  refine ⟨(shear u w ∘ shear w y) ∘ shear y z,
    combine (combine (shear_change uw) (shear_change wy)) (shear_change (Ne.symm hz.2.2)),
    ?_, fun j => ?_⟩
  · have h := formula v
    simp only [allv, bit, Bool.xor_self, if_true, Bool.false_eq_true, if_false] at h
    omega
  · have h := formula (m j)
    have small := old j
    rcases long_gain (m j u) (m j w) (m j y) (m j z) with g | ⟨hu,hw,hy,hz'⟩
    · omega
    · have ne : weight (m j) ≠ 3 := fun e => by
        have := safe j e hu hy
        simp [hw] at this
      simp only [hu,hw,hy,hz',bit] at h
      simp at h
      simp only [Function.comp_apply]
      omega

assert_kernel_only TetraStereo.Combinatorics.ContactPath.preserves_checks
assert_kernel_only TetraStereo.Combinatorics.ContactPath.restore

end TetraStereo.Combinatorics.ContactPath
