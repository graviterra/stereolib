import TetraStereo.Engine.RingAlkeneAuxiliary
import TetraStereo.Engine.RingOccurrenceHandParity

/-! Read the whole exocyclic monoalkene with its target π copies retained
and counted once. A shared donor can supply a new assignment when both
plans agree on the physical tetrahedral parities for every geometry. -/
namespace TetraStereo.Engine.RingMonoalkeneCopyAudit
open OneCenter RingAlkeneAuxiliary
open LocalizedGenericMarkedRecalculation (Geometry readback? mirror)
open private planWithCore? assembleEnds? EndPlan.selection from TetraStereo.Engine.RingAlkeneAuxiliary
open private relative_readback from TetraStereo.Engine.RingOccurrenceHandParity

/-- Fully written natural-abundance C/H/halogen models, allowing saturated
neutral oxygen and trivalent carbon cations. All multiple-bond order belongs
to a single C=C outside the ring. Every oxygen and halogen is singly bonded. -/
def supported (m : RawMolecule) (p q : Nat) : Bool :=
  m.stereochemicalAdmissible? && m.atomZAt p == 6 && m.atomZAt q == 6 &&
  m.bondOrder p q == 2 && m.bonds.all (fun b => b.kind == .single ||
    (b.kind == .double && RingCoreCopies.joins [(p,q)] b.source b.target)) &&
  m.atoms.zipIdx.all (fun (a,i) => !a.aromatic && a.isotope?.isNone && a.explicitHydrogens == 0 &&
    match a.element with
    | .C => (a.charge == 0 && m.incidentBondOrderSum i == 4) ||
        (a.charge == 1 && (m.writtenNeighbors i).length == 3 && m.incidentBondOrderSum i == 3)
    | .O => a.charge == 0 && m.incidentBondOrderSum i == 2
    | .H | .F | .Cl | .Br | .I => a.charge == 0 && m.incidentBondOrderSum i == 1
    | _ => false) && RingMonoalkeneReport.Exocyclic.exocyclicAxis m p q

/-- There are no remote double bonds in the admitted graph. Keep the
geometric face unmeasured even when both ends rank constitutionally. -/
private def compile? (m : RawMolecule) (p q : Nat) (once : Bool) : Option BondPlan := do
  let axis := [(p,q)]
  let project := RingCoreCopies.project (RingCoreCopies.joins axis)
    (RingCoreCopies.joins (if once then axis else []))
  let rank := planWithCore? m (fun _ _ _ => some none) project
  let l ← rank p q
  let r ← rank q p
  match EndPlan.selection l,EndPlan.selection r with
  | (a,b,.ranked),(x,y,.ranked) => return .coupled ⟨p,q,a,b,x,y⟩ .ranked .ranked
  | _,_ => assembleEnds? (fun _ => none) p q l r

structure Plans where
  retained : Option BondPlan
  countedOnce : Option BondPlan

def plans? (m : RawMolecule) (i j : Nat) : Option Plans := do
  let p := min i j
  let q := max i j
  guard (supported m p q)
  return ⟨compile? m p q false, compile? m p q true⟩

def Plans.read (ps : Plans) (g : Geometry) : Option StereoOutcome × Option StereoOutcome :=
  (ps.retained.bind (BondPlan.outcome? g), ps.countedOnce.bind (BondPlan.outcome? g))

/-- For a fixed ordering of the four physical neighbours, the two paths can
tie or take one of two opposite priorities. -/
def signature (base : List Nat) (f : SharedHandFrame) : Option Bool :=
  let even := RawMolecule.permutationIsEven
  if even f.firstOrder == even f.secondOrder then none
  else some (even base != even f.firstOrder)

private def applySignature (sig : Option Bool) (hand : Option RS) (face : Option Bool) :
    Option StereoOutcome := do
  let odd ← sig
  let h ← hand
  let c ← face
  let first := if odd then h.swap else h
  return .enantiomorphicDoubleBond (if (first == .R) == c then .seqCis else .seqTrans)

/-- Measure one tetrahedron and the alkene face. The two permutation signs
determine the entire shared-donor assignment, also at undefined geometry. -/
theorem from_signature (f : SharedHandFrame) (g : Geometry) (base : List Nat)
    (four : base.length = 4) (nd : base.Nodup)
    (l : base.Perm f.firstOrder) (r : base.Perm f.secondOrder) :
    f.outcome? g = applySignature (signature base f) (readback? g base) (f.rays.measure g) := by
  simp only [SharedHandFrame.outcome?,relative_readback g l four nd,relative_readback g r four nd,
    signature,applySignature]
  cases RawMolecule.permutationIsEven base <;> cases RawMolecule.permutationIsEven f.firstOrder <;>
    cases RawMolecule.permutationIsEven f.secondOrder <;> cases readback? g base with
    | none => rfl
    | some h => cases h <;> cases f.rays.measure g <;> rfl

/-- On a measured nondegenerate donor and face, equality for a single
geometry is equivalent to equality for the three-way classification. -/
theorem shared_outcome_eq_iff (l r : SharedHandFrame) (g : Geometry) (base : List Nat)
    (four : base.length = 4) (nd : base.Nodup) (l₁ : base.Perm l.firstOrder)
    (l₂ : base.Perm l.secondOrder) (r₁ : base.Perm r.firstOrder) (r₂ : base.Perm r.secondOrder)
    (face : l.rays.measure g = r.rays.measure g) {h : RS} {c : Bool}
    (donor : readback? g base = some h) (measured : r.rays.measure g = some c) :
    l.outcome? g = r.outcome? g ↔ signature base l = signature base r := by
  rw [from_signature l g base four nd l₁ l₂,from_signature r g base four nd r₁ r₂,face,donor,measured]
  rcases signature base l with _ | ⟨_ | _⟩ <;> rcases signature base r with _ | ⟨_ | _⟩ <;>
    cases h <;> cases c <;> decide

/-- A successful certificate agrees with *both* independently compiled full
plans on every geometry, including missing points and degenerate tetrahedra. -/
def Plans.shared? (ps : Plans) : Option {f : SharedHandFrame //
    ∀ g, ps.read g = (f.outcome? g, f.outcome? g)} :=
  match hl : ps.retained, hr : ps.countedOnce with
  | some (.shared l), some (.shared r) =>
    if h : l.rays = r.rays ∧ l.donor = r.donor ∧ l.firstOrder.length = 4 ∧ l.firstOrder.Nodup ∧
        l.firstOrder.Perm l.secondOrder ∧ l.firstOrder.Perm r.firstOrder ∧
        l.firstOrder.Perm r.secondOrder ∧ signature l.firstOrder l = signature l.firstOrder r then
      some ⟨l,by
        obtain ⟨face,_,four,nd,second,rightFirst,rightSecond,sig⟩ := h
        intro g
        unfold Plans.read
        rw [hl,hr]
        change (l.outcome? g,r.outcome? g) = (l.outcome? g,l.outcome? g)
        exact Prod.ext rfl (by
          rw [from_signature l g l.firstOrder four nd (.refl _) second,
            from_signature r g l.firstOrder four nd rightFirst rightSecond,sig,face])⟩
    else none
  | _,_ => none

/-- Use the existing molecular reader first. A new outcome requires a
geometry-independent shared donor certificate and a defined geometric reading. -/
def stereoFromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option StereoOutcome :=
  (RingAlkeneAuxiliary.stereoFromRaw? m g i j).orElse fun _ => do
    guard (g.positions.length == m.atomCount)
    let ps ← plans? m i j
    let f ← ps.shared?
    f.val.outcome? (fun k => g.positions[k]?)

theorem preserves {m g i j x} (h : RingAlkeneAuxiliary.stereoFromRaw? m g i j = some x) :
    stereoFromRaw? m g i j = some x := by simp [stereoFromRaw?,h]

/-- Any newly filled entry has the same assigned outcome under both copy
policies. The certificate also applies to every remeasurement of the graph. -/
theorem newly_assigned {m g i j x} (missing : RingAlkeneAuxiliary.stereoFromRaw? m g i j = none)
    (ok : stereoFromRaw? m g i j = some x) :
    ∃ ps, plans? m i j = some ps ∧ ps.read (fun k => g.positions[k]?) = (some x,some x) := by
  simp only [stereoFromRaw?,missing,Option.orElse_none] at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ps,got,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨f,_,out⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨ps,got,by rw [f.property,out]⟩

theorem stereoFromRaw_mirror (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    stereoFromRaw? m ⟨g.positions.map CartesianPoint3.reflectX⟩ i j =
      (stereoFromRaw? m g i j).map RingMonoalkeneReport.Exocyclic.reflectBondOutcome := by
  let geom : Geometry := fun k => g.positions[k]?
  have coord : (fun k => (g.positions.map CartesianPoint3.reflectX)[k]?) = mirror geom := by
    funext k
    simp [geom,mirror]
  simp only [stereoFromRaw?,RingAlkeneAuxiliary.stereoFromRaw_mirror,List.length_map,coord]
  cases RingAlkeneAuxiliary.stereoFromRaw? m g i j with
  | some x => rfl
  | none =>
    cases g.positions.length == m.atomCount <;> simp only [Option.map_none,Option.orElse_none] <;> try rfl
    cases plans? m i j with
    | none => simp
    | some ps =>
      cases hc : ps.shared? with
      | none => simp [hc]
      | some frame => simpa [hc,geom] using frame.val.outcome_mirror geom

end TetraStereo.Engine.RingMonoalkeneCopyAudit

assert_kernel_only TetraStereo.Engine.RingMonoalkeneCopyAudit.from_signature
assert_kernel_only TetraStereo.Engine.RingMonoalkeneCopyAudit.shared_outcome_eq_iff
assert_kernel_only TetraStereo.Engine.RingMonoalkeneCopyAudit.Plans.shared?
assert_kernel_only TetraStereo.Engine.RingMonoalkeneCopyAudit.preserves
assert_kernel_only TetraStereo.Engine.RingMonoalkeneCopyAudit.newly_assigned

assert_kernel_only TetraStereo.Engine.RingMonoalkeneCopyAudit.stereoFromRaw_mirror
