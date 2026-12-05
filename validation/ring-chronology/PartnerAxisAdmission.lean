import PartnerPolicyCertificate
import RawAvoidingComponent

/-! Exocyclic topology of the expanded shared-donor scaffolds at every ring size. -/
namespace PartnerAxisAdmission
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RawRingClosure RawAvoidingComponent
open PartnerRingTopology PartnerDepth.Molecules PartnerHydrogenInventory
open private arm_edges from PartnerRingTopology
open private exterior? from TetraStereo.Engine.RingAlkeneAuxiliary
open TetraStereo.Engine.RingMonoalkeneReport.Exocyclic
open private Exocyclic.onRing from TetraStereo.Engine.RingMonoalkeneReport
open private allocated_shape target_singleton count_length from PartnerHydrogenLeaves
open private good from PartnerForkLabels

private def side (n a : Nat) : Prop :=
  a = 1 ∨ (7+4*(n+4) ≤ a ∧ a < 7+4*(n+4)+2*n+6)

private theorem heavy_separator (n : Nat) (once high : Bool) (e : RawBond)
    (he : e ∈ (skeleton n once high).bonds) :
    (e.source = 0 ∧ e.target = 1) ∨ (side n e.source ↔ side n e.target) := by
  rcases e with ⟨a,b,k⟩
  rw [heavy_bonds,List.mem_append] at he
  rcases he with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false,RawBond.mk.injEq] at h
    rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · right; simp [side]; omega
  · right
    obtain ⟨s,hs,member⟩ := List.mem_flatMap.mp h
    have shape := ((in_segment s a b k).mp member).2
    simp only [segments,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [side] at shape ⊢ <;> omega

/-- Every added hydrogen inherits its unique heavy owner's side, so the computed
cut continues to accept after expansion, at every length and in both scaffolds. -/
theorem partition (n : Nat) (once high : Bool) :
    (RingAxisCut.partition? (molecularGraph n once high) 0 1).isSome = true := by
  let raw := skeleton n once high
  let m := molecularGraph n once high
  let base := 8*n+35
  let ks := counts n once high
  let extra := allocated 0 base ks
  let colour (a : Nat) : Prop := if a < base then side n a else
    ∃ e ∈ extra, e.target = a ∧ side n e.source
  have targets : extra.map RawBond.target = List.range' base ks.sum := allocated_targets ..
  have lengthKs : ks.length = base := count_length n once high
  have rawSize : raw.atomCount = base := (heavy_counts n once high).1
  have size : m.atomCount = 24*n+85 := expanded_size n once high
  apply partition_of_separator (PartnerRootTotal.admitted n once high).1
    (by change 1 < m.atomCount; omega) colour (by simp [colour,base,side])
    (by simp [colour,base,side])
  intro e he
  have member := (family_bonds n once high).mem_iff.mp he
  rcases List.mem_append.mp member with old|leaf
  · obtain ⟨s,t,_⟩ := good n once high e old
    change e.source < raw.atomCount at s
    change e.target < raw.atomCount at t
    rw [rawSize] at s t
    exact (heavy_separator n once high e old).imp id
      (fun same => Or.inr (by simpa [colour,s,t] using same))
  · have src := (allocated_shape ks 0 base leaf).1
    simp only [Nat.zero_add,lengthKs] at src
    have dst : e.target ∈ extra.map RawBond.target := List.mem_map.mpr ⟨e,leaf,rfl⟩
    rw [targets] at dst
    have outside := (List.mem_range'_1.mp dst).1
    right; right
    simp only [colour,if_pos src,if_neg (Nat.not_lt.mpr outside)]
    refine ⟨fun h => ⟨e,leaf,rfl,h⟩,?_⟩
    rintro ⟨f,hf,eq,hs⟩
    have same : f ∈ extra.filter (fun x => x.target == e.target) :=
      List.mem_filter.mpr ⟨hf,by simp [eq]⟩
    rw [target_singleton extra e (by rw [targets]; exact List.nodup_range') leaf] at same
    simpa [List.mem_singleton.mp same] using hs

/-- The two written exterior neighbours are connected through the shared donor
after removing the near endpoint. Together with the cut this proves the actual
production exocyclic-axis predicate on the entire family. -/
theorem exocyclic (n : Nat) (once high : Bool) :
    RingMonoalkeneReport.Exocyclic.exocyclicAxis (molecularGraph n once high) 0 1 = true := by
  let m := molecularGraph n once high
  have well := (PartnerRootTotal.admitted n once high).1
  have size : m.atomCount = 24*n+85 := expanded_size n once high
  have via (right : Bool) : Reaches m 0 (start n right) 2 ∧ Reaches m 0 2 (start n right) := by
    let xs := arm n right ++ [2]
    have chain : xs.IsChain (Linked m) := (arm_edges n once high right).tail
    have off : 0 ∉ xs := by cases right <;> simp [xs,arm,start,List.mem_range'_1]
    have a : start n right ∈ xs := by simp [xs,arm,List.mem_range'_1]
    have b : 2 ∈ xs := by simp [xs]
    exact ⟨chain_reaches xs chain off a b,chain_reaches xs chain off b a⟩
  have path := (via false).1.trans (via true).2
  have seen := (search well 0 (start n false) (by change start n false < m.atomCount; simp [start]; omega) _).mpr path
  have ext := PartnerNearPlan.exterior n once high
  unfold exterior? at ext
  have row : (m.writtenNeighbors 0).erase 1 = [start n false,start n true] := by
    split at ext <;> simp_all [m]
  have ring : Exocyclic.onRing m 0 1 = true := by
    simpa [Exocyclic.onRing,row] using seen
  unfold exocyclicAxis
  exact Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (Or.inl ring),partition n once high⟩

end PartnerAxisAdmission
assert_kernel_only PartnerAxisAdmission.partition
assert_kernel_only PartnerAxisAdmission.exocyclic
