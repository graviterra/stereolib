import SharedPlanarWitness
import PartnerCoordinateWitness

/-! Exact agreement of the two compiled policies and the production shared-donor fallback. -/
namespace PartnerPolicyCertificate
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary RingMonoalkeneCopyAudit
open RawMolecule
open SharedFrameCertificate SharedFrameSeparation LocalizedGenericMarkedRecalculation
open PartnerRingTopology PartnerFourRayOrder PartnerDonorBranches PartnerCoordinateWitness
open private points from PartnerCoordinateWitness
open private baseAtoms carbon geom from PartnerDepth
open private supportedBy from TetraStereo.Engine.RingAlkeneConfiguration
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit

def frame (n : Nat) (once high s : Bool) : SharedHandFrame :=
  ⟨PartnerBondFrame.axis n,2,n+5,atomOrder n false (incomingWins once high s),
    atomOrder n true (incomingWins once high s)⟩

def plans (n : Nat) (once high : Bool) : Plans :=
  let m := molecularGraph n once high
  ⟨compile? m 0 1 false,compile? m 0 1 true⟩

private theorem assembled (n : Nat) (once high : Bool) :
    plans n once high = pair (frame n once high false) (frame n once high true) := by
  simp only [plans,PartnerCompiledOrder.compiled,pair,frame]

private theorem nodup (n : Nat) (right wins : Bool) : (atomOrder n right wins).Nodup := by
  cases right <;> cases wins <;> simp [atomOrder,incoming,tether,start] <;> omega

private theorem perm (n : Nat) (r w s v : Bool) : (atomOrder n r w).Perm (atomOrder n s v) := by
  apply (List.perm_ext_iff_of_nodup (nodup ..) (nodup ..)).mpr
  intro x
  cases r <;> cases w <;> cases s <;> cases v <;> simp [atomOrder] <;> tauto

private theorem compatible (n : Nat) (once high : Bool) :
    Compatible (frame n once high false) (frame n once high true) := by
  refine ⟨rfl,rfl,?_,nodup ..,perm ..,perm ..,perm ..⟩
  cases once <;> cases high <;> rfl

private theorem proper (n : Nat) : Proper (PartnerBondFrame.axis n) := by
  simp [Proper,PartnerBondFrame.axis,start,PartnerPendantPaths.entry,PartnerPendantInventory.base,
    PartnerHalogenSpheres.alkeneArm]
  omega

private theorem outcome (n : Nat) (once high s : Bool) (g : Geometry) :
    (frame n once high s).outcome? g = run n once high s g := by
  rw [run,PartnerCompiledOrder.compiled]; rfl

/-- The real certificate on the two compiled plans succeeds precisely on the placement
that gives the same output under either copy treatment on all coordinate maps. -/
theorem accepted (n : Nat) (once high : Bool) :
    (plans n once high).shared?.isSome ↔ high = once := by
  rw [assembled,SharedFrameCertificate.complete (proper n) (compatible n once high)]
  simp only [outcome]
  constructor
  · intro agree
    have sample := agree (coordinates n once high)
    rw [descriptor,descriptor] at sample
    cases once <;> cases high <;> simp_all [incomingWins]
  · rintro rfl g
    exact (by simpa only [run,beq_self_eq_true,if_true] using
      (PartnerCompiledOrder.copy_treatments n high high g).symm)

/-- The physical donor hydrogen lies outside the alkene face. Requiring this face to
be exactly planar leaves the distinction between the two compiled treatments intact. -/
theorem planar_agreement (n : Nat) (once high : Bool) :
    (∀ g : Geometry, SharedPlanarWitness.Planar (PartnerBondFrame.axis n) g →
      run n once high false g = run n once high true g) ↔ high = once := by
  have external : ¬ (frame n once high false).firstOrder ⊆ SharedPlanarWitness.atoms (PartnerBondFrame.axis n) := by
    intro sub
    have member : 8*n+35 ∈ (frame n once high false).firstOrder := by
      simp [frame,atomOrder]
    have impossible := sub member
    simp [SharedPlanarWitness.atoms,PartnerBondFrame.axis,start,PartnerPendantPaths.entry,
      PartnerPendantInventory.base,PartnerHalogenSpheres.alkeneArm] at impossible
    omega
  simp only [← outcome]
  change (∀ g, SharedPlanarWitness.Planar (frame n once high false).rays g → _ = _) ↔ _
  rw [SharedPlanarWitness.agreement_iff (proper n) (compatible n once high)]
  rw [← assembled,accepted]
  exact or_iff_left external

theorem saved_planar (n : Nat) (once high : Bool) :
    SharedPlanarWitness.Planar (PartnerBondFrame.axis n) (coordinates n once high) := by
  obtain ⟨p,q,a,b,x,y,_⟩ := points n once high
  have flat {i P} (mem : i ∈ SharedPlanarWitness.atoms (PartnerBondFrame.axis n))
      (val : coordinates n once high i = some P) : P.z = 0 := by
    simp only [SharedPlanarWitness.atoms,PartnerBondFrame.axis,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
  intro i hi j hj k hk l hl A B C D ea eb ec ed
  simp [CartesianPoint3.orientedVolume,flat hi ea,flat hj eb,flat hk ec,flat hl ed]

/-- The public copy-audit reader's exact fallback, preserving its prior reader, admission and
coordinate-length checks. In the disagreement placement it cannot add an assignment. -/
theorem public_fallback (n : Nat) (once high : Bool) (g : SpatialConfiguration) :
    let m := molecularGraph n once high
    RingMonoalkeneCopyAudit.stereoFromRaw? m g 0 1 =
      (RingAlkeneAuxiliary.stereoFromRaw? m g 0 1).orElse fun _ =>
        if g.positions.length == m.atomCount && supported m 0 1 && high == once then
          run n once high false (fun i => g.positions[i]?) else none := by
  intro m
  unfold RingMonoalkeneCopyAudit.stereoFromRaw?
  congr 1
  funext _
  by_cases len : g.positions.length = m.atomCount
  · by_cases admission : supported m 0 1 = true
    · have ps : plans? m 0 1 = some (plans n once high) := by simp [plans?,admission,plans,m] at *
      simp [len,admission,ps,guard]
      cases hf : (plans n once high).shared? with
      | none =>
        have ne : high ≠ once := fun eq => by have := (accepted n once high).mpr eq; simp [hf] at this
        simp [ne]
      | some f =>
        have eq := (accepted n once high).mp (by simp [hf])
        have same := congrArg Prod.fst (f.property (fun i => g.positions[i]?))
        simp only [eq,↓reduceIte]
        subst once
        exact same.symm
    · simp [len,admission,plans?,guard]
  · simp [len,guard]

/-- The neutral diene always fails the monoalkene admission test because its remote
double bond survives hydrogen expansion. Its fallback therefore delegates to the prior reader. -/
theorem diene_admission (n : Nat) (high : Bool) : supported (molecularGraph n false high) 0 1 = false := by
  let m := molecularGraph n false high
  let remote : RawBond := ⟨3,4,.double⟩
  have heavy : remote ∈ (PartnerDepth.Molecules.skeleton n false high).bonds := by rw [heavy_bonds]; simp [remote]
  have kept : remote ∈ m.bonds := (PartnerDepth.Molecules.skeleton n false high).withExplicitHydrogens_oldBond_mem remote heavy
  cases claim : supported m 0 1 with
  | false => rfl
  | true =>
    unfold supported at claim
    simp only [Bool.and_eq_true] at claim
    have bad := List.all_eq_true.mp claim.1.1.2 remote kept
    contradiction

theorem diene_public (n : Nat) (high : Bool) (g : SpatialConfiguration) :
    RingMonoalkeneCopyAudit.stereoFromRaw? (molecularGraph n false high) g 0 1 =
      RingAlkeneAuxiliary.stereoFromRaw? (molecularGraph n false high) g 0 1 := by
  rw [public_fallback]
  simp [diene_admission]

private theorem charged (n : Nat) (high : Bool) :
    RingAlkeneConfiguration.supportedWithIsotopes (molecularGraph n true high) = false := by
  let raw := PartnerDepth.Molecules.skeleton n true high
  let cation : AtomSpec := {carbon with charge := 1, explicitHydrogens? := some 0}
  have baseLen : (baseAtoms n true).length = 7+4*(n+4) := by simp [baseAtoms]
  have heavy : raw.atomAt? 3 = some cation := by
    simp only [raw,PartnerDepth.Molecules.skeleton,RawMolecule.atomAt?,listGet?_eq_getElem?,List.append_assoc,
      List.getElem?_append_left (show 3 < (baseAtoms n true).length by rw [baseLen]; omega)]
    simp [baseAtoms,List.getElem?_set,cation]; omega
  have after := raw.withExplicitHydrogens_atomAt?_of_lt _ _ heavy
  have row : (materializedAtomSpec cation,3) ∈ (molecularGraph n true high).atoms.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa only [RawMolecule.atomAt?,listGet?_eq_getElem?] using after)
  cases ok : RingAlkeneConfiguration.supportedWithIsotopes (molecularGraph n true high) with
  | false => rfl
  | true =>
    unfold RingAlkeneConfiguration.supportedWithIsotopes supportedBy at ok
    simp only [Bool.and_eq_true] at ok
    have atom := List.all_eq_true.mp ok.2 _ row
    simp [materializedAtomSpec,cation] at atom

theorem dication_prior (n : Nat) (high : Bool) (g : SpatialConfiguration) :
    RingAlkeneAuxiliary.stereoFromRaw? (molecularGraph n true high) g 0 1 = none := by
  simp [RingAlkeneAuxiliary.stereoFromRaw?,bondPlan?,fromReadings?,charged,guard]

/-- On the saved coordinates only the monoalkene admission test remains for the Br dication.
The F dication is unassigned for every coordinate map. -/
theorem dication_public (n : Nat) (high : Bool) :
    let m := molecularGraph n true high
    RingMonoalkeneCopyAudit.stereoFromRaw? m (geom m n) 0 1 =
      if supported m 0 1 && high then some (.enantiomorphicDoubleBond .seqTrans) else none := by
  intro m
  rw [public_fallback,dication_prior]
  simp only [Option.orElse_none,geom,List.length_map,List.length_range,m,beq_self_eq_true,Bool.true_and]
  change (if _ then run n true high false (coordinates n true high) else none) = _
  rw [descriptor]
  cases high <;> simp [incomingWins]

theorem dication_fluorine (n : Nat) (g : SpatialConfiguration) :
    RingMonoalkeneCopyAudit.stereoFromRaw? (molecularGraph n true false) g 0 1 = none := by
  rw [public_fallback,dication_prior]
  simp

end PartnerPolicyCertificate
assert_kernel_only PartnerPolicyCertificate.accepted
assert_kernel_only PartnerPolicyCertificate.public_fallback
assert_kernel_only PartnerPolicyCertificate.diene_public
assert_kernel_only PartnerPolicyCertificate.dication_public
assert_kernel_only PartnerPolicyCertificate.dication_fluorine
assert_kernel_only PartnerPolicyCertificate.planar_agreement
assert_kernel_only PartnerPolicyCertificate.saved_planar
