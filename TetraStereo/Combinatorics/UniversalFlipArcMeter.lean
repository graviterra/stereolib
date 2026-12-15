import TetraStereo.Combinatorics.UniversalFlipSpokes
import TetraStereo.Combinatorics.UniversalFlipSelect
import Mathlib.Data.List.Sort

/-!
# Checking all spoke floors by one prefix scan

First sum the ordinary side lengths on the cyclic index list. At each
site the forward distance is the prefix before that side, and the
reverse distance is the total minus this prefix. The eager scan uses
one addition, one subtraction, two comparisons, two conjunctions and
one traversal step per index. The same list-input convention as for
`selectM` applies. The proofs require no sign restrictions.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonCage.Runtime

variable {n : ℕ} (h d : Fin (n+3) → ℚ)

private def scanM (total : ℚ) : ℚ → List (Fin (n+3)) → Meter Bool
  | _, [] => unitOp true
  | p, i::xs =>
    let a := unitOp (decide (d i ≤ p))
    let b := (unitOp (total-p)).localOp fun r => decide (d i ≤ r)
    (a.and b).and ((unitOp (p+h i)).next fun q => scanM total q xs)

def arcM : Meter Bool :=
  (sumM h (List.finRange (n+3))).next fun t => scanM h d t 0 (List.finRange (n+3))

private def before (xs : List (Fin (n+3))) (i : Fin (n+3)) : ℚ :=
  ∑ j ∈ xs.toFinset.filter (fun j => j < i), h j

private theorem scan_spec (total p : ℚ) (xs : List (Fin (n+3)))
    (ord : xs.Pairwise (· < ·)) :
    (scanM h d total p xs).out = true ↔
      ∀ i ∈ xs, d i ≤ p + before h xs i ∧ d i ≤ total - (p + before h xs i) := by
  induction xs generalizing p with
  | nil => simp [scanM,unitOp]
  | cons i xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    have first : before h (i::xs) i = 0 := by
      have e : (i::xs).toFinset.filter (fun j => j < i) = ∅ := by
        ext j
        simp only [Finset.mem_filter,List.mem_toFinset,List.mem_cons,
          Finset.notMem_empty,iff_false,not_and]
        rintro (rfl|hj)
        · exact lt_irrefl _
        exact (head j hj).not_gt
      rw [before,e,Finset.sum_empty]
    have later (j) (hj : j ∈ xs) : before h (i::xs) j = h i + before h xs j := by
      have notin : i ∉ xs := fun hi => (lt_irrefl _ (head i hi))
      simp [before,Finset.filter_insert,head j hj,notin]
    simp only [scanM,Meter.and,Meter.both,Meter.localOp,unitOp,Meter.next,
      Bool.and_eq_true,decide_eq_true_eq,List.forall_mem_cons,first,add_zero,ih _ tail]
    exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by
      rw [later j hj,add_assoc]

theorem arcM_iff : (arcM h d).out = true ↔
    ArcFloor (fun i => (d i : ℝ)) (fun i => (h i : ℝ)) := by
  have total : (sumM h (List.finRange (n+3))).out = ∑ j, h j := by
    rw [(sumM_spec _ _).1,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [arcM,Meter.next,total,scan_spec _ _ _ _ _ (List.sortedLT_finRange _).pairwise,
    List.mem_finRange,true_implies,zero_add,ArcFloor]
  apply forall_congr'
  intro i
  have back : returnArc (fun j => (h j : ℝ)) i.val =
      (∑ j, (h j : ℝ)) - forwardArc (fun j => (h j : ℝ)) i.val := by
    rw [← arc_sum _ i.val,add_sub_cancel_left]
  rw [le_radius_iff,back]
  simp only [forwardArc,before,List.toFinset_finRange,Fin.lt_def]
  norm_cast

private theorem scan_steps (total p : ℚ) (xs : List (Fin (n+3))) :
    (scanM h d total p xs).steps = 7*xs.length+1 := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs ih =>
    simp only [scanM,Meter.and,Meter.both,Meter.localOp,unitOp,Meter.next,
      List.length_cons,ih]
    omega

theorem arcM_steps : (arcM h d).steps = 9*(n+3)+3 := by
  simp only [arcM,Meter.next,scan_steps,(sumM_spec _ _).2,List.length_finRange]
  omega

/-- Equality on both arcs, violations on each side, and a positive
demand at the origin. A negative floor is allowed. -/
theorem arcM_boundary :
    let run := fun a b c e : ℚ => (arcM (n := 1) ![1,2,2,1] ![a,b,c,e]).out
    run (-1) 1 3 1 = true ∧ run 0 (101/100) 3 1 = false ∧
    run 0 1 3 (101/100) = false ∧ run (1/100) 1 3 1 = false := by
  decide +kernel

assert_kernel_only arcM_iff
assert_kernel_only arcM_steps
assert_kernel_only arcM_boundary

end TetraStereo.Combinatorics.Universal.Flip.Cone
