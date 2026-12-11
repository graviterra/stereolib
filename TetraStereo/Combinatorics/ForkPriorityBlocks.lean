import Mathlib.Data.List.Dedup
import TetraStereo.Combinatorics.ForkMultiplicityOrder

/-! # Fork comparison with tied constitutional blocks

The input supplies the order of the constitutional priority blocks and the
auxiliary class of each child. Equal-priority children may be permuted
independently. The block reading sorts classes descending inside each block.
The global reading sorts all classes and breaks a multiset tie by the block
reading. Neither comparison assigns the blocks or the classes from a molecule.
-/
namespace TetraStereo.Combinatorics.ForkPriorityBlocks

open DuplicateMassCancellation ForkMultiplicityOrder

variable {α : Type*} [LinearOrder α]

/-- Blocks occur in inherited priority order. Only the classes within a block are sorted. -/
def canonicalBlocks (bs : List (List α)) : List (List α) :=
  bs.map (List.insertionSort (· ≥ ·))

/-- Read each canonical block before moving to the next lower-priority block. -/
def blockWord (bs : List (List α)) : List α := (canonicalBlocks bs).flatten

theorem canonicalBlocks_perm {bs cs : List (List α)} (h : List.Forall₂ List.Perm bs cs) :
    canonicalBlocks bs = canonicalBlocks cs := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hab _ ih =>
    have hp := ((List.perm_insertionSort (· ≥ ·) a).trans hab).trans
      (List.perm_insertionSort (· ≥ ·) b).symm
    simp only [canonicalBlocks, List.map_cons, List.cons.injEq] at *
    exact ⟨hp.eq_of_pairwise' (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _), ih⟩

theorem blockWord_perm (bs : List (List α)) : (blockWord bs).Perm bs.flatten := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih => exact (List.perm_insertionSort _ b).append ih

def blockOrder (bs cs : List (List α)) : Ordering := compare (blockWord bs) (blockWord cs)

def globalOrder (bs cs : List (List α)) : Ordering := classFirst (blockWord bs) (blockWord cs)

/-- Both readings descend to the quotient by independent permutations in every block. -/
theorem order_invariant {bs bs' cs cs' : List (List α)}
    (hb : List.Forall₂ List.Perm bs bs') (hc : List.Forall₂ List.Perm cs cs') :
    blockOrder bs cs = blockOrder bs' cs' ∧ globalOrder bs cs = globalOrder bs' cs' := by
  simp only [blockOrder, globalOrder, blockWord, canonicalBlocks_perm hb, canonicalBlocks_perm hc,
    and_self]

/-- When all children share a constitutional priority, both readings sort the
entire row and agree for every alphabet and width. -/
theorem single_block_agrees (a b : List α) : globalOrder [a] [b] = blockOrder [a] [b] := by
  simp only [globalOrder, blockOrder, classFirst, rowOrder, blockWord, canonicalBlocks,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    (List.pairwise_insertionSort (· ≥ ·) a).insertionSort_eq,
    (List.pairwise_insertionSort (· ≥ ·) b).insertionSort_eq]
  cases compare (a.insertionSort (· ≥ ·)) (b.insertionSort (· ≥ ·)) <;> rfl

private theorem countWins_word (bs cs : List (List α)) :
    CountWins (blockWord bs) (blockWord cs) ↔ CountWins bs.flatten cs.flatten := by
  simp only [CountWins, (blockWord_perm bs).count_eq, (blockWord_perm cs).count_eq]

/-- A reversal requires opposite decisions at the first unequal canonical position
and the highest class of unequal total multiplicity. -/
theorem disagrees_iff_position (bs cs : List (List α)) (h : bs.flatten.length = cs.flatten.length) :
    globalOrder bs cs ≠ blockOrder bs cs ↔
      (FirstLoses (blockWord bs) (blockWord cs) ∧ CountWins bs.flatten cs.flatten) ∨
      (FirstLoses (blockWord cs) (blockWord bs) ∧ CountWins cs.flatten bs.flatten) := by
  have hw := (blockWord_perm bs).length_eq.trans (h.trans (blockWord_perm cs).length_eq.symm)
  simp only [globalOrder, blockOrder, disagrees_iff _ _ hw, countWins_word]

/-- All earlier blocks have equal class multisets. In the first unequal block,
the highest class with unequal counts occurs more often on the right. -/
def FirstBlockLoses : List (List α) → List (List α) → Prop
  | a :: bs, b :: cs =>
    CountWins b a ∨ ((∀ c, a.count c = b.count c) ∧ FirstBlockLoses bs cs)
  | _, _ => False

private theorem compare_append_equal_width (a b u v : List α) (h : a.length = b.length) :
    compare (a ++ u) (b ++ v) = (compare a b).then (compare u v) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, List.compare_cons_cons, ih ys h]
      cases compare x y <;> rfl

private theorem rowOrder_lt_iff (a b : List α) : rowOrder a b = .lt ↔ CountWins b a := by
  rw [← rowOrder_gt_iff]
  unfold rowOrder
  rw [Std.OrientedOrd.eq_swap (a := b.insertionSort (· ≥ ·))]
  cases compare (a.insertionSort (· ≥ ·)) (b.insertionSort (· ≥ ·)) <;> decide

/-- Under the common constitutional partition, the first deciding block gives
the same ordering as reading the complete canonical word. -/
theorem firstBlockLoses_iff {bs cs : List (List α)}
    (shape : List.Forall₂ (fun a b : List α => a.length = b.length) bs cs) :
    FirstBlockLoses bs cs ↔ blockOrder bs cs = .lt := by
  induction shape with
  | nil => simp [FirstBlockLoses, blockOrder, blockWord, canonicalBlocks]
  | @cons a b bs cs hab _ ih =>
    change _ ↔ compare (a.insertionSort (· ≥ ·) ++ blockWord bs)
      (b.insertionSort (· ≥ ·) ++ blockWord cs) = .lt
    rw [compare_append_equal_width _ _ _ _ (by simpa using hab)]
    change _ ↔ (rowOrder a b).then (blockOrder bs cs) = .lt
    rw [Ordering.then_eq_lt, rowOrder_lt_iff, rowOrder_eq_iff, ← ih]
    rfl

omit [LinearOrder α] in
private theorem len_shape {bs cs : List (List α)}
    (h : List.Forall₂ (fun a b : List α => a.length = b.length) bs cs) :
    bs.flatten.length = cs.flatten.length := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hab, ih]

/-- Exact disagreement test on any fixed ordered partition, using only counts
inside the first unequal block and counts in the whole row. -/
theorem disagrees_iff_block {bs cs : List (List α)}
    (shape : List.Forall₂ (fun a b : List α => a.length = b.length) bs cs) :
    globalOrder bs cs ≠ blockOrder bs cs ↔
      (FirstBlockLoses bs cs ∧ CountWins bs.flatten cs.flatten) ∨
      (FirstBlockLoses cs bs ∧ CountWins cs.flatten bs.flatten) := by
  have hs : List.Forall₂ (fun a b : List α => a.length = b.length) cs bs := by
    induction shape with
    | nil => exact .nil
    | cons h _ ih => exact .cons h.symm ih
  have hl := len_shape shape
  have hw := (blockWord_perm bs).length_eq.trans (hl.trans (blockWord_perm cs).length_eq.symm)
  rw [disagrees_iff_position _ _ hl, firstLoses_iff hw, firstLoses_iff hw.symm,
    firstBlockLoses_iff shape, firstBlockLoses_iff hs]
  rfl

/-- The four ordered compositions of a three-child row. -/
inductive ThreeShape | oneOneOne | oneTwo | twoOne | three
  deriving DecidableEq, Repr

/-- Split an inherited triple into its specified constitutional blocks. -/
def splitThree : ThreeShape → List Nat → List (List Nat)
  | .oneOneOne, [a,b,c] => [[a],[b],[c]]
  | .oneTwo, [a,b,c] => [[a],[b,c]]
  | .twoOne, [a,b,c] => [[a,b],[c]]
  | .three, [a,b,c] => [[a,b,c]]
  | _, _ => []

/-- Distinct canonical assignments, counting a permutation of tied children once. -/
def threeRows (s : ThreeShape) (k : Nat) : List (List (List Nat)) :=
  ((triples k).map fun xs => canonicalBlocks (splitThree s xs)).dedup

theorem nodup_threeRows (s : ThreeShape) (k : Nat) : (threeRows s k).Nodup :=
  List.nodup_dedup _

theorem mem_threeRows {s : ThreeShape} {k : Nat} {r : List (List Nat)} :
    r ∈ threeRows s k ↔
      ∃ a < k, ∃ b < k, ∃ c < k, canonicalBlocks (splitThree s [a,b,c]) = r := by
  simp only [threeRows, List.mem_dedup, List.mem_map, mem_triples]
  constructor
  · rintro ⟨xs, ⟨a,ha,b,hb,c,hc,rfl⟩,hr⟩
    exact ⟨a,ha,b,hb,c,hc,hr⟩
  · rintro ⟨a,ha,b,hb,c,hc,hr⟩
    exact ⟨_, ⟨a,ha,b,hb,c,hc,rfl⟩,hr⟩

/-- Orient the unordered pairs by their block reading and count strict reversals. -/
def threeReversalCount (s : ThreeShape) (k : Nat) : Nat :=
  let rows := threeRows s k
  (rows.map fun a => (rows.filter fun b => blockOrder a b == .lt && globalOrder a b == .gt).length).sum

def threeCensus (k : Nat) : List (Nat × Nat) :=
  [ThreeShape.oneOneOne, .oneTwo, .twoOne, .three].map fun s =>
    ((threeRows s k).length, threeReversalCount s k)

theorem binary_three_census : threeCensus 2 = [(8,1),(6,1),(6,0),(4,0)] := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ternary_three_census : threeCensus 3 = [(27,54),(18,23),(18,13),(10,0)] := by decide

end TetraStereo.Combinatorics.ForkPriorityBlocks
