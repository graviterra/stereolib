import TetraStereo.UniversalProof.NextFrontier.NativeRingRuntimeGraphFacts
import TetraStereo.KernelOnly

/-! Check structural stereo admission against bond records, validating only the
neighbour rows explicitly stored at real atoms. -/
namespace TetraStereo.Engine.RingRecordAdmission
open OneCenter RawMolecule
open TetraStereo.UniversalProof.NativeRawRecordBoundsProofs.GeneratedRuntimeRootRecovery
open TetraStereo.UniversalProof.NativeRingRuntimeGraphFacts

/-- Only supplied rows at real atoms need comparing with the bond records.
The parser may supply a partial neighbour table, for example after explicit
hydrogens have been added. Unlisted rows are constructed from the bonds. -/
def storedRows? (m : RawMolecule) : Bool :=
  (List.range (min m.atomCount m.neighborOrder.length)).all fun i =>
    decide ((m.writtenNeighbors i).Perm (recordNeighbors m i))

def admit? (m : RawMolecule) : Bool := m.admissible? && storedRows? m

private theorem fallback_row {m : RawMolecule} {i : Nat} (absent : m.neighborOrder[i]? = none) :
    m.writtenNeighbors i = recordNeighbors m i := by
  simp only [writtenNeighbors,absent]
  rfl

private theorem rows_iff (m : RawMolecule) (valid : m.Admissible) :
    m.WrittenNeighborExact ↔ storedRows? m = true := by
  rw [storedRows?,List.all_eq_true]
  constructor
  · intro exactRows i hi
    have small := List.mem_range.mp hi
    have real : i < m.atomCount := lt_of_lt_of_le small (min_le_left _ _)
    obtain ⟨nd,bounded,adj⟩ := WrittenNeighborExact.at m exactRows ⟨i,real⟩
    apply decide_eq_true
    apply (List.perm_ext_iff_of_nodup nd (recordNeighbors_nodup m valid.2 i)).mpr
    intro j
    by_cases hj : j < m.atomCount
    · exact (adj ⟨j,hj⟩).trans (recordNeighbor_positive_iff m valid.1 i j).symm
    · exact ⟨fun h => False.elim (hj (bounded j h)),fun h => False.elim (hj (recordNeighbor_bounds valid.1 h).1)⟩
  · intro stored
    apply WrittenNeighborExact.of_at m
    intro c
    have perm : (m.writtenNeighbors c.val).Perm (recordNeighbors m c.val) := by
      by_cases present : c.val < m.neighborOrder.length
      · exact of_decide_eq_true (stored c.val (List.mem_range.mpr (lt_min c.isLt present)))
      · have absent : m.neighborOrder[c.val]? = none :=
          List.getElem?_eq_none (Nat.le_of_not_gt present)
        simpa only [fallback_row absent] using List.Perm.refl (recordNeighbors m c.val)
    refine ⟨perm.symm.nodup (recordNeighbors_nodup m valid.2 _),?_,?_⟩
    · intro j h
      exact (recordNeighbor_bounds valid.1 (perm.mem_iff.mp h)).1
    · intro j
      exact perm.mem_iff.trans (recordNeighbor_positive_iff m valid.1 _ _)

/-- Exact agreement with the original molecular admission guard, including
invalid edge records, invalid stored rows, and fallback neighbour lists. -/
theorem admit_eq (m : RawMolecule) : admit? m = m.stereochemicalAdmissible? := by
  cases h : m.admissible? with
  | false => simp [admit?,stereochemicalAdmissible?,h]
  | true =>
    have eqv := rows_iff m ((admissible?_eq_true_iff m).mp h)
    simpa only [admit?,stereochemicalAdmissible?,h,Bool.true_and] using
      (Bool.eq_iff_iff.mpr eqv.symm : storedRows? m = m.writtenNeighborExact?)

/-- A molecule with no separately supplied neighbour order uses the incident
bond projection at both ends. Well-formed, unique bonds therefore certify the
entire adjacency check without testing all pairs of atoms. -/
theorem from_bonds (m : RawMolecule) (fallback : m.neighborOrder = []) :
    m.stereochemicalAdmissible? = m.admissible? := by
  rw [← admit_eq]
  simp [admit?,storedRows?,fallback]

end TetraStereo.Engine.RingRecordAdmission
assert_kernel_only TetraStereo.Engine.RingRecordAdmission.from_bonds
assert_kernel_only TetraStereo.Engine.RingRecordAdmission.admit_eq
