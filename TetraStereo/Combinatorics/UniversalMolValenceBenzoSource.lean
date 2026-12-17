import TetraStereo.Combinatorics.UniversalMolValenceSpinSource
import TetraStereo.Combinatorics.UniversalMolResonanceBenzoData

/-!
# Four named contributors on one parsed fused-ring skeleton

Check the entire list of formal placements from the hydrogen-expanded
source. Sort each list of unordered edge keys by odd endpoint. Matching
these against the four permutations includes all closure edges. This
check uses only formal bond and electron budgets.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
open Equiv Valence Valence.SpinSource

def table := (Lewis.placements source).map byRight

theorem from_table {A : Perm (Fin 14)} (ha : pairs A ∈ table) :
    SpinSource.Matches source A := by
  obtain ⟨ds,hd,he⟩ := List.mem_map.mp ha
  exact ⟨ds,hd,he ▸ (List.perm_insertionSort (fun a b => SpinSource.right a ≤ SpinSource.right b) ds).symm⟩

set_option maxRecDepth 15000
set_option maxHeartbeats 5500000

/-- Direct runtime replay, including distinctness after sorting. -/
def audit (rows : List (List (ℕ × ℕ))) : Bool :=
  rows.length == 34 && decide rows.Nodup && [P,Q,R,S].all fun A => rows.contains (pairs A)

#guard audit table

open OneCenter
open MolQuery (expanded)

def chosen (m : RawMolecule) (A : Perm (Fin 14)) :=
  (Lewis.edges m).filter fun e => (pairs A).contains e.edgeKey

def confirms (src : String) (A : Perm (Fin 14)) : Bool :=
  match parseAndNormalizeOpenSMILESCertified src with
  | .error _ => false
  | .ok c =>
    let m := expanded c
    let ds := chosen m A
    ((List.finRange m.atomCount).all fun i => Lewis.localOK #[] m i &&
      decide (Lewis.degree ds i = Lewis.need #[] m i)) &&
    decide (byRight (ds.map RawBond.edgeKey) = pairs A)

theorem confirms_sound (src : String) (A : Perm (Fin 14)) (h : confirms src A = true) :
    SpinSource.Matches src A := by
  unfold confirms at h
  cases p : parseAndNormalizeOpenSMILESCertified src with
  | error _ => simp [p] at h
  | ok c =>
    simp only [p,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
      decide_eq_true_eq] at h
    let m := expanded c
    let ds := chosen m A
    have found : ds ∈ Lewis.choices #[] m := by
      rw [← Lewis.recover,Lewis.allocation_iff]
      exact ⟨fun i => (h.1 i).1,⟨List.filter_sublist,fun i => (h.1 i).2⟩,rfl⟩
    rw [SpinSource.Matches,Lewis.placements,p]
    refine ⟨ds.map RawBond.edgeKey,List.mem_map_of_mem found,?_⟩
    rw [← h.2]
    exact (List.perm_insertionSort (fun a b => SpinSource.right a ≤ SpinSource.right b) _).symm

theorem four_checks : [P,Q,R,S].all (confirms source) = true := by decide +kernel

theorem four_placements : SpinSource.Matches source P ∧ SpinSource.Matches source Q ∧
    SpinSource.Matches source R ∧ SpinSource.Matches source S := by
  have h := List.all_eq_true.mp four_checks
  exact ⟨confirms_sound _ _ (h P (by simp)),confirms_sound _ _ (h Q (by simp)),
    confirms_sound _ _ (h R (by simp)),confirms_sound _ _ (h S (by simp))⟩

assert_kernel_only from_table
assert_kernel_only confirms_sound
assert_kernel_only four_checks
assert_kernel_only four_placements
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
