import PartnerPendantKeys
import TetraStereo.Engine.RingCorePriorityDirection

/-! A first strict Rule 1a substitution can cross arbitrarily many unranked
forks. Sibling order may change. Observed marker counts certify strictness. -/
namespace PartnerSortedContexts
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand PartnerLocalPrefix
open RawLocalizedActualConstructedKeyTransport
open private before stack from TetraStereo.Engine.RingRationalLigand
open private same_root table_refl from TetraStereo.Engine.RingCorePriorityDirection
open private stack_perm skip_rows atom from PartnerCopyCorridor
open private take_sort take_merge strict_take from TetraStereo.Engine.RingCoreDistance

abbrev Row := List (List Nat × ℚ)
def rowCount (z : ℚ) (r : Row) := r.countP (fun e => e.2 == z)
def occurrences (z : ℚ) (t : Table) := (t.map (rowCount z)).sum

private theorem padded (z : ℚ) (t : Table) (h : Nat) (bound : t.length ≤ h) :
    ((List.range h).map fun d => rowCount z (t.getD d [])).sum = occurrences z t := by
  induction t generalizing h with
  | nil => simp [occurrences,rowCount]
  | cons r rs ih =>
    cases h with
    | zero => simp at bound
    | succ h =>
      rw [List.range_succ_eq_map]
      simp only [List.map_cons,List.sum_cons,List.getD_cons_zero,List.getD_cons_succ,List.map_map,Function.comp_def]
      rw [ih h (by simpa using bound)]
      rfl

theorem merge_count (z : ℚ) (ts : List Table) :
    occurrences z (mergeAtomicValueObserved ts) = (ts.map (occurrences z)).sum := by
  unfold occurrences mergeAtomicValueObserved
  simp only [List.map_map,Function.comp_def,rowCount,List.countP_flatMap,
    prefixCanonicalAtomicValueLayer,List.countP_map]
  change ((List.range _).map fun d => (ts.zipIdx.map fun e => rowCount z (e.1.getD d [])).sum).sum = _
  have atDepth (d : Nat) := sum_map_zipIdx_fst (fun t : Table => rowCount z (t.getD d [])) ts 0
  simp_rw [atDepth]
  rw [sum_comm_nat]
  congr 1
  apply List.map_congr_left
  intro t ht
  apply padded
  simpa [List.foldl_map] using le_foldl_max_of_mem (ts.map List.length) 0 t.length (List.mem_map_of_mem ht)

theorem stack_count (z q : ℚ) (ts : List Table) :
    occurrences z (stack q ts) = (if q == z then 1 else 0) + (ts.map (occurrences z)).sum := by
  change rowCount z [([],q)] + occurrences z (mergeAtomicValueObserved (ts.insertionSort before)) = _
  rw [merge_count,((List.perm_insertionSort before ts).map (occurrences z)).sum_eq]
  simp [rowCount,List.countP_cons]

theorem stack_take (q : ℚ) (ts : List Table) (h : Nat) :
    (stack q ts).take (h+1) = stack q (ts.map (List.take h)) := by
  change ([([],q)] :: mergeAtomicValueObserved (ts.insertionSort before)).take (h+1) = _
  simp only [List.take_succ_cons,take_merge,take_sort]
  rfl

/-- The larger key wins at the indicated sphere. The independent count is
a witness that survives sorting when a sibling moves into a different slot. -/
structure FirstGreater (z : ℚ) (d : Nat) (a b : Table) : Prop where
  earlier : a.take d = b.take d
  ordered : compareTable (a.take (d+1)) (b.take (d+1)) = .gt
  counted : occurrences z (a.take (d+1)) ≠ occurrences z (b.take (d+1))

/-- Extra siblings need agree only through the deciding sphere. The larger and
smaller child may each occupy a different slot in the two production sorts. -/
theorem FirstGreater.parent {z d a b} (h : FirstGreater z d a b) (q : ℚ) {as bs : List Table}
    (siblings : (as.map (List.take (d+1))).Perm (bs.map (List.take (d+1)))) :
    FirstGreater z (d+1) (stack q (a::as)) (stack q (b::bs)) := by
  have shallow := siblings.map (List.take d)
  simp only [List.map_map,Function.comp_def,List.take_take,Nat.min_eq_left (Nat.le_succ d)] at shallow
  have same := stack_perm (x := q) (siblings.cons (b.take (d+1)))
  have weak : before (a.take (d+1)) (b.take (d+1)) := by simp [before,h.ordered]
  have reflex (ts : List Table) : List.Forall₂ before ts ts := List.forall₂_same.mpr (fun k _ => table_refl k)
  have ge := same_root q (List.Forall₂.cons weak (reflex (as.map (List.take (d+1)))))
  rw [same] at ge
  have different : occurrences z (stack q (a.take (d+1)::as.map (List.take (d+1)))) ≠
      occurrences z (stack q (b.take (d+1)::bs.map (List.take (d+1)))) := by
    rw [stack_count,stack_count]
    simp only [List.map_cons,List.sum_cons,((siblings.map (occurrences z)).sum_eq),ne_eq,Nat.add_left_cancel_iff,Nat.add_right_cancel_iff]
    exact h.counted
  constructor
  · simp only [stack_take,List.map_cons,h.earlier]
    exact stack_perm (shallow.cons _)
  · simp only [stack_take,List.map_cons]
    cases cmp : compareTable _ _ with
    | lt => simp [before,cmp] at ge
    | eq => exact False.elim (different (congrArg _ ((compareSparseCanonicalLayers_rat_eq_iff _ _).mp cmp)))
    | gt => rfl
  · simpa only [stack_take,List.map_cons] using different

theorem FirstGreater.full {z d a b} (h : FirstGreater z d a b) : compareTable a b = .gt :=
  (strict_take _ _ _ _ (show compareTable (a.take (d+1)) (b.take (d+1)) ≠ .eq by rw [h.ordered]; decide)).trans h.ordered

open PartnerPendantKeys

/-- An explicit terminal substitution supplies the signed witness at the
complete alkyl-arm profile, including hydrogen entries on its last sphere. -/
theorem halo_pair (k : Nat) (heavy light : ℚ) (wins : compareRule1aValue heavy light = .gt)
    (distinct : heavy ≠ light) : FirstGreater heavy k (profile k heavy) (profile k light) := by
  obtain ⟨xs,hs,len,shape⟩ := common_rows k
  have size (v : ℚ) : (profile k v).length = k+1 := by simp [shape,len]
  have whole (v : ℚ) : (profile k v).take (k+1) = profile k v := List.take_of_length_le (size v ▸ le_rfl)
  constructor
  · rw [shape,shape,← len]
    simp
  · rw [whole,whole,shape,shape,skip_rows]
    simp [compareTable,compareSparseCanonicalLayers,compareSparseCanonicalLayer,List.compareLex_cons_cons,
      compareSparseCanonicalEntry_samePath,wins]
  · rw [whole,whole,shape,shape]
    simp [occurrences,rowCount,Ne.symm distinct]

end PartnerSortedContexts
assert_kernel_only PartnerSortedContexts.FirstGreater.parent
assert_kernel_only PartnerSortedContexts.FirstGreater.full
assert_kernel_only PartnerSortedContexts.halo_pair
