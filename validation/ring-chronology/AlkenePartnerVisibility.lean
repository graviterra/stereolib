import CoreCopyControl

/-! Test whether a terminal occurrence of the opposite alkene carbon can
carry enough information to reconstruct a complete whole-bond reading. -/
namespace AlkenePartnerVisibility
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PendantDonorTransfer (Fork)
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private PendantBondDescriptor.point from PendantBondDescriptor
open LocalizedGenericMarkedRecalculation (Geometry)

private def capped (q : Nat) : CanonicalSourceTree → CanonicalSourceTree
  | .node p cs => .node p (.ofList (cs.toList.filter fun (.node n _) =>
      n.atom != q || match n.provenance with | .multipleBondDuplicate _ => true | _ => false))

/-- A preorder record includes the arity, so its list determines the entire
ordered tree, including repeated occurrences of the same physical atom. -/
structure Entry where
  occurrence : CanonicalBranchNode
  arity : Nat
  atom : Option AtomSpec
  order : Nat
  deriving DecidableEq

structure Observation where
  near : List Entry
  far : Nat × Nat
  deriving DecidableEq

mutual
  private def labels (m : RawMolecule) : CanonicalSourceTree → List Entry
    | .node n cs => ⟨n, cs.toList.length, m.atoms[n.atom]?, m.bondOrder n.parent n.atom⟩ :: forestLabels m cs
  private def forestLabels (m : RawMolecule) : CanonicalSourceForest → List Entry
    | .nil => []
    | .cons t ts => labels m t ++ forestLabels m ts
end

/-- Entire ordered near-end occurrence tree after retaining only the terminal
pi duplicate across the root bond. Preserve every visible atom record and
bond multiplicity, together with the far end's physical senior and junior IDs. -/
def observation? (m : RawMolecule) (p q : Nat) : Option Observation := do
  let tree := capped q (← comparisonRoot? m p)
  let far ← RingMonoalkeneReport.Exocyclic.strictReferences? m q p
  return ⟨labels m tree, far⟩

private def outcome (m : RawMolecule) (once : Bool) (g : Geometry) :=
  (compile? m 0 1 once).bind (RingAlkeneAuxiliary.BondPlan.outcome? g)

open private PendantDonorTransfer.skeleton from PendantDonorTransfer

private def isomerSkeleton (f : Fork) (methoxy : Bool) : RawMolecule := Id.run do
  let m := PendantDonorTransfer.skeleton f false
  let x := m.atomCount-1
  let c := AtomSpec.aliphatic .C
  let o := AtomSpec.aliphatic .O
  return {m with
    atoms := (m.atoms.set x (if methoxy then o else c)) ++ [if methoxy then c else o]
    bonds := m.bonds ++ [⟨x,x+1,.single⟩]}

private def isomer (f : Fork) (methoxy : Bool) := (isomerSkeleton f methoxy).withExplicitHydrogens

/-- Both constitutional isomers have the same positions, including hydrogen
positions. Atom x+1 is the distal atom of the hydroxymethyl or methoxy group. -/
private def pose (f : Fork) : SpatialConfiguration :=
  let x := if f == .neutral then 16 else 14
  ⟨(List.range (isomer f false).atomCount).map fun i =>
    if i == x+1 then ⟨5,2,1⟩ else PendantBondDescriptor.point f (if i > x+1 then i-1 else i)⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

private theorem inventory (f : Fork) :
    (isomer f false).atoms.Perm (isomer f true).atoms := by cases f <;> decide +kernel

private theorem admissible (f : Fork) (b : Bool) :
    (isomer f b).stereochemicalAdmissible? = true := by
  have raw : (isomerSkeleton f b).stereochemicalAdmissible? = true := by
    cases f <;> cases b <;> decide +kernel
  exact ((isomer f b).stereochemicalAdmissible?_eq_true_iff).mpr
    ((isomerSkeleton f b).withExplicitHydrogens_preserves_stereochemicalAdmissible
      ((isomerSkeleton f b).stereochemicalAdmissible?_eq_true_iff.mp raw))

private theorem supported (f : Fork) (b : Bool) :
    RingMonoalkeneCopyAudit.supported (isomer f b) 0 1 = true := by
  unfold RingMonoalkeneCopyAudit.supported
  rw [admissible]
  cases f <;> cases b <;> decide +kernel

theorem collision (f : Fork) :
    observation? (isomer f false) 0 1 = observation? (isomer f true) 0 1 ∧
    (observation? (isomer f false) 0 1).isSome = true := by cases f <;> decide +kernel

private def answer (f : Fork) (methoxy once : Bool) : StereoOutcome :=
  match f with
  | .neutral => .alkene (if methoxy && !once then .Z else .E)
  | .cation => .enantiomorphicDoubleBond (if !methoxy && once then .seqCis else .seqTrans)

theorem assignments (f : Fork) (methoxy once : Bool) :
    outcome (isomer f methoxy) once (fun i => (pose f).positions[i]?) =
      some (answer f methoxy once) := by cases f <;> cases methoxy <;> cases once <;> decide +kernel

/-- Even a reader supplied the entire atom inventory (including charges),
the same coordinate table, and the far-end priority order cannot reproduce
all assigned readings from the capped near-end view, for either policy. -/
theorem no_capped_reader (once : Bool) :
    ¬ ∃ read : Option Observation → Multiset AtomSpec → SpatialConfiguration → Option StereoOutcome,
    ∀ (m : RawMolecule) (g : SpatialConfiguration) (d : StereoOutcome),
      RingMonoalkeneCopyAudit.supported m 0 1 = true → g.positions.length = m.atomCount →
      outcome m once (fun i => g.positions[i]?) = some d →
      read (observation? m 0 1) (m.atoms : Multiset AtomSpec) g = some d := by
  rintro ⟨read,correct⟩
  let f := if once then Fork.cation else Fork.neutral
  have size : (pose f).positions.length = (isomer f false).atomCount := by simp [pose]
  have atoms : ((isomer f false).atoms : Multiset AtomSpec) = (isomer f true).atoms :=
    Quot.sound (inventory f)
  have left := correct _ _ _ (supported f false) size (assignments f false once)
  have right := correct _ _ _ (supported f true) (size.trans (inventory f).length_eq) (assignments f true once)
  rw [(collision f).1,atoms] at left
  have wrong := Option.some.inj (left.symm.trans right)
  cases once <;> simp [f,answer] at wrong

open private CoreCopyControl.block from CoreCopyControl

def replay : IO Unit := do
  for f in [Fork.neutral, .cation] do
    for methoxy in [false, true] do
      let name := (if f == .neutral then "neutral" else "cation") ++
        (if methoxy then "-methoxy" else "-hydroxymethyl")
      for mirror in [false, true] do
        let pos := (pose f).positions
        let g := if mirror then ⟨pos.map CartesianPoint3.reflectX⟩ else pose f
        let m := isomer f methoxy
        let expected : Option StereoOutcome := match f, methoxy with
          | .neutral, false => some (.alkene .E)
          | .cation, true => some (.enantiomorphicDoubleBond (if mirror then .seqCis else .seqTrans))
          | _, _ => none
        for (p,q) in [(0,1),(1,0)] do
          unless ringAlkeneStereoFromRaw? m g p q == expected do
            throw (IO.userError s!"unexpected public reading for {name} at {p},{q}")
        CoreCopyControl.block (name ++ (if mirror then "-mirror" else "")) m g
          (if f == .neutral then [2,3] else [2]) 4 (if f == .neutral then 16 else 14)

end AlkenePartnerVisibility
assert_kernel_only AlkenePartnerVisibility.collision
assert_kernel_only AlkenePartnerVisibility.assignments
assert_kernel_only AlkenePartnerVisibility.no_capped_reader
#eval AlkenePartnerVisibility.replay
