import TetraStereo.Examples.CumuleneRingAdmission

/-! The physical graph admits just one possible tetrahedral donor atom. An
occurrence can contribute a hand only if it is a real visit to this atom. -/
namespace TetraStereo.Examples.CumuleneRingFamily
open OneCenter Engine RawMolecule
open private start r carbonCount fork TetraStereo.Examples.CumuleneRingFamily.donor from TetraStereo.Examples.CumuleneRingFamily
open private RawTrees.row RawTrees.pairRow RawTrees.hydrogenRow RawTrees.terminal_row RawTrees.far_row
  RawTrees.axis_row RawTrees.methyl_row RawTrees.donor_row RawTrees.fork_row RawTrees.branch_row RawTrees.ethyl_row
  from TetraStereo.Examples.CumuleneRingRawTrees
open private RawTrees.neighbors from TetraStereo.Examples.CumuleneRingAdmission
open private RingAlkeneAuxiliary.tetraCandidate RingAlkeneAuxiliary.armWithDonors? RingAlkeneAuxiliary.EdgeReader
  from TetraStereo.Engine.RingAlkeneAuxiliary
set_option autoImplicit false

/-- Index of the carbon shared by the two physical ring paths. -/
abbrev sharedDonor := TetraStereo.Examples.CumuleneRingFamily.donor

private theorem shared_index (k : Nat) : sharedDonor k = k+4 := rfl

private def degreeTest (k : Nat) (es : List (Nat × ParsedBondKind)) : Prop :=
  es.length = 4 ∧ ((es.map Prod.fst).filter fun w => decide (carbonCount k ≤ w)).length ≤ 1

private theorem carbon_degree (k v : Nat) (carbon : v < carbonCount k) :
    degreeTest k (RawTrees.row k v) ↔ v = sharedDonor k := by
  by_cases first : v=0
  · subst v; simp [degreeTest,RawTrees.terminal_row,shared_index]
  by_cases axis : v < far k
  · rw [RawTrees.axis_row _ _ (by omega) axis]; simp [degreeTest,shared_index,far] at *; omega
  by_cases last : v = far k
  · subst v; rw [RawTrees.far_row]; simp [degreeTest,far,shared_index]
  by_cases before : v < start k 0
  · have three : v=far k+1 ∨ v=sharedDonor k ∨ v=fork k := by simp [start,far,shared_index,fork] at *; omega
    rcases three with rfl | rfl | rfl
    · rw [RawTrees.methyl_row]; simp (disch := omega) [List.filter_cons,degreeTest,carbonCount,start,r,far,shared_index]
    · rw [RawTrees.donor_row]; simp (disch := omega) [List.filter_cons,if_neg,degreeTest,carbonCount,start,r]
    · rw [RawTrees.fork_row]; simp [degreeTest,fork,shared_index]
  by_cases arms : v < start k 4
  · have block : start k 0 ≤ v ∧ v < start k 0 + 4*r k := by simp [start] at *; omega
    have ne : v ≠ sharedDonor k := by simp [start,shared_index] at before ⊢; omega
    -- Every carbon in the four subdivided arms has two explicit hydrogen neighbours.
    simp (disch := omega) [List.filter_cons,if_pos,degreeTest,RawTrees.row,RawTrees.hydrogenRow,RawTrees.pairRow,block,ne,List.filter_append]
    omega
  have ne : v ≠ sharedDonor k := by simp [start,r,shared_index] at arms ⊢; omega
  by_cases bare : v < start k 4+k
  · have hr := RawTrees.branch_row k (v-start k 4) (by omega)
    dsimp only at hr
    rw [show start k 4 + (v-start k 4) = v by omega] at hr
    simp [hr,degreeTest,ne]
  · have ends : v=start k 4+k ∨ v=start k 4+k+1 := by simp [carbonCount] at carbon; omega
    rcases ends with rfl | rfl
    · rw [(RawTrees.ethyl_row k).1]
      by_cases z : k=0 <;> simp (disch := omega) [List.filter_cons,if_pos,if_neg,degreeTest,shared_index,carbonCount,start,r,fork,z]
      omega
    · rw [(RawTrees.ethyl_row k).2]
      simp (disch := omega) [List.filter_cons,if_pos,degreeTest,shared_index,carbonCount,start,r]
      omega

private theorem degree_at (k v : Nat) (bound : v < (molecule k).atomCount) :
    degreeTest k (RawTrees.row k v) ↔ ((molecule k).writtenNeighbors v).length = 4 ∧
      (((molecule k).writtenNeighbors v).filter fun w => (molecule k).atomZAt w == 1).length ≤ 1 := by
  have exactRow := RawMolecule.WrittenNeighborExact.at _ (RawTrees.structural_admission k).2 ⟨v,bound⟩
  have eq := List.filter_congr (l := (molecule k).writtenNeighbors v) (p := fun w => (molecule k).atomZAt w == 1)
    (q := fun w => decide (carbonCount k ≤ w)) (fun w hw => by
      dsimp only
      rw [physical_element k w (exactRow.2.1 _ hw)]
      split <;> simp_all)
  rw [eq,RawTrees.neighbors]; simp [degreeTest]

/-- The production candidate predicate is exactly a real occurrence of carbon k+4.
This holds even for attempted lookups outside the molecule. -/
theorem unique_donor (k : Nat) (n : CanonicalBranchNode) :
    RingAlkeneAuxiliary.tetraCandidate (molecule k) n = true ↔
      n.provenance = .realAtom ∧ n.atom = sharedDonor k := by
  have inside : sharedDonor k < carbonCount k := by simp [shared_index,carbonCount,start,r]; omega
  have count : carbonCount k < (molecule k).atomCount := by rw [atom_count]; simp [carbonCount,start,r]; omega
  by_cases inRange : n.atom < (molecule k).atomCount
  · have degrees := degree_at k n.atom inRange
    by_cases carbon : n.atom < carbonCount k
    · rw [carbon_degree _ _ carbon] at degrees
      cases tag : n.provenance <;>
        simp [RingAlkeneAuxiliary.tetraCandidate,CanonicalBranchNode.forcedLeaf,tag,physical_element _ _ inRange,carbon]
      tauto
    · have diff : n.atom ≠ sharedDonor k := by omega
      simp [RingAlkeneAuxiliary.tetraCandidate,physical_element _ _ inRange,carbon,diff]
  · have diff : n.atom ≠ sharedDonor k := by omega
    have z : (molecule k).atomZAt n.atom = 0 := by
      simp only [RawMolecule.atomZAt,RawMolecule.atomAt?,RingHydrogenCompletion.listGet?_eq_getElem?]
      rw [List.getElem?_eq_none (by change (molecule k).atomCount ≤ n.atom; omega)]
    simp [RingAlkeneAuxiliary.tetraCandidate,z,diff]

/-- Every entry emitted in either arm's donor list has this physical identity.
Occurrence paths and multiplicities are retained by the reader. -/
theorem arm_donors (k a : Nat) (edge : RingAlkeneAuxiliary.EdgeReader) (root : CanonicalSourceTree)
    (xs : List (List CanonicalNatEntry)) (ds : List CanonicalSourceEntry)
    (read : RingAlkeneAuxiliary.armWithDonors? (molecule k) edge a root = some (xs,ds)) :
    ∀ e ∈ ds, e.2.provenance = .realAtom ∧ e.2.atom = sharedDonor k := by
  unfold RingAlkeneAuxiliary.armWithDonors? at read
  obtain ⟨key,_,out⟩ := Option.bind_eq_some_iff.mp read
  cases out
  intro e he
  exact (unique_donor _ _).mp (List.mem_filter.mp he).2

end TetraStereo.Examples.CumuleneRingFamily
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.arm_donors
