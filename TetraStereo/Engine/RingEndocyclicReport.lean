import TetraStereo.Engine.RingMonoalkeneReport
import TetraStereo.OneCenter.P93CyclicConfiguration
import TetraStereo.OneCenter.ProductionCIPReachability

/-! Endocyclic E/Z on a neutral, fully written, monocyclic hydrocarbon with one C=C. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingEndocyclicReport
open OneCenter RingMonoalkeneReport
open RawMolecule (CanonicalBranchKey)
open LocalizedGenericMarkedRecalculation (Geometry mirror)

private def edges (m : RawMolecule) := m.bonds.map fun b => (b.source,b.target)

/-- After removing the axis, all atoms must be reachable and the remaining
graph must have V-1 edges. This excludes acyclic, fused and disconnected inputs. -/
def spansAfterCut (m : RawMolecule) (p q : Nat) : Bool :=
  let seen := RawMolecule.reachableWithoutEdge (p,q) m.atomCount (edges m) [p] [p]
  m.bonds.length == m.atomCount && (List.range m.atomCount).all seen.contains

/-- Follow single bonds in the tree left by cutting the axis. -/
private def pathTo? (m : RawMolecule) (goal : Nat) : Nat → List Nat → Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, seen, v =>
    if v == goal then some (v::seen).reverse
    else ((m.writtenNeighbors v).filter fun w => m.bondOrder v w == 1 && !seen.contains w).findSome?
      (pathTo? m goal fuel (v::seen))

structure Axis where
  p : Nat
  q : Nat
  path : List Nat
  deriving DecidableEq, Repr

/-- The two endpoints are joined by the double bond and by this simple path
of single bonds. Its number of vertices is the ring size. -/
def Axis.Realizes (m : RawMolecule) (axis : Axis) : Prop :=
  spansAfterCut m axis.p axis.q = true ∧ m.bondOrder axis.p axis.q = 2 ∧
  axis.path.head? = some axis.p ∧ axis.path.getLast? = some axis.q ∧ axis.path.Nodup ∧
  axis.path.IsChain (fun a b => m.bondOrder a b = 1)

private def verifiedAxis? (m : RawMolecule) : Option {a : Axis // a.Realizes m} := do
  let [db] := m.bonds.filter (fun b => b.kind == .double) | none
  let p := db.source
  let q := db.target
  if hs : spansAfterCut m p q = true then
    let path ← pathTo? m q (m.atomCount+1) [] p
    if h : m.bondOrder p q = 2 ∧ path.head? = some p ∧ path.getLast? = some q ∧
        path.Nodup ∧ path.IsChain (fun a b => m.bondOrder a b = 1) then
      return ⟨⟨p,q,path⟩,hs,h⟩
  none

def axis? (m : RawMolecule) := (verifiedAxis? m).map Subtype.val

theorem axis_sound {m : RawMolecule} {a : Axis} (ok : axis? m = some a) : a.Realizes m := by
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact v.property

/-- On every accepted axis the alternate path belongs to a spanning graph
with V-1 remaining bonds. Each real atom is reachable without the C=C. -/
theorem Axis.cut_reachable {m : RawMolecule} {a : Axis} (valid : a.Realizes m) :
    m.bonds.length = m.atomCount ∧ ∀ i < m.atomCount,
      Relation.ReflTransGen (RawMolecule.UnblockedListEdge (a.p,a.q) (edges m)) a.p i := by
  have h := valid.1
  simp only [spansAfterCut,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    List.mem_range,List.contains_iff_mem] at h
  exact ⟨h.1,fun i hi => RawMolecule.reachableWithoutEdge_from_singleton_sound
    (a.p,a.q) _ _ (h.2 i hi)⟩

/-- Only use Rule 1a spheres reached before the other end of the stereogenic
unit. The complete molecular key must give the same strict order. -/
def separated (q depth : Nat) (senior junior : CanonicalBranchKey) : Bool :=
  let away := fun k : CanonicalBranchKey => (k.sourceNodes.take depth).all fun layer =>
    layer.all fun occurrence => occurrence.2.atom != q
  away senior && away junior &&
    RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
      (senior.rule1a.take depth) (junior.rule1a.take depth) == .gt &&
    RawMolecule.compareCanonicalBranchKeys senior junior == .gt

def Strict (m : RawMolecule) (p q depth a b : Nat) : Prop :=
  [a,b].Perm ((m.writtenNeighbors p).erase q) ∧ ∃ x y,
    key? m p a = some x ∧ key? m p b = some y ∧ separated q depth x y = true

private def verifiedOrder? (m : RawMolecule) (p q depth : Nat) :
    Option {ab : Nat × Nat // Strict m p q depth ab.1 ab.2} := do
  match ns : (m.writtenNeighbors p).erase q with
  | [a,b] =>
    let ⟨x,hx⟩ ← (key? m p a).attach
    let ⟨y,hy⟩ ← (key? m p b).attach
    if h : separated q depth x y then
      return ⟨(a,b),ns ▸ List.Perm.refl _,x,y,hx,hy,h⟩
    if h : separated q depth y x then
      return ⟨(b,a),ns ▸ List.Perm.swap ..,y,x,hy,hx,h⟩
    none
  | _ => none

def order? (m : RawMolecule) (p q depth : Nat) := (verifiedOrder? m p q depth).map Subtype.val

theorem order_sound {m : RawMolecule} {p q depth a b : Nat}
    (ok : order? m p q depth = some (a,b)) : Strict m p q depth a b := by
  obtain ⟨v,_,hv⟩ := Option.map_eq_some_iff.mp ok
  simpa only [hv] using v.property

inductive Reading where
  | omitted
  | assigned (stereo : AlkeneEZ)
  deriving DecidableEq, Repr

def readAxis? (m : RawMolecule) (g : Geometry) (a : Axis) : Option Reading := do
  match ← BlueBookP93.Cyclic.MonocyclicDoubleBondPolicy a.path.length 1 with
  | .permanentlyOmit => return .omitted
  | .requireEZ =>
    let depth := a.path.length - 2
    let (l,l') ← order? m a.p a.q depth
    let (r,r') ← order? m a.q a.p depth
    let cis ← Exocyclic.cisArm? g a.p a.q l l' r r'
    return .assigned (if cis then .Z else .E)

/-- Outer failure leaves the request undetermined. Omission is the independent
P-91.2.2 monocycle naming decision, made before coordinate interpretation. -/
def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) : Option Reading := do
  guard (supported m && g.positions.length == m.atomCount)
  readAxis? m (fun i => g.positions[i]?) (← axis? m)

/-- A published E/Z has an actual ring, the source-required size, strict
physical ligand pairs on both ends and the corresponding four-sign reading. -/
theorem assigned_certificate {m : RawMolecule} {g : SpatialConfiguration} {d : AlkeneEZ}
    (got : fromRaw? m g = some (.assigned d)) :
    ∃ (a : Axis) (l lo r ro : Nat), a.Realizes m ∧ 8 ≤ a.path.length ∧
      Strict m a.p a.q (a.path.length-2) l lo ∧ Strict m a.q a.p (a.path.length-2) r ro ∧
      Exocyclic.cisArm? (fun i => g.positions[i]?) a.p a.q l lo r ro = some (d == .Z) := by
  cases ha : axis? m with
  | none => simp [fromRaw?,ha,guard] at got
  | some a =>
    have read : readAxis? m (fun i => g.positions[i]?) a = some (.assigned d) := by
      cases hg : (supported m && g.positions.length == m.atomCount) <;>
        simp_all [fromRaw?,guard]
    cases hp : BlueBookP93.Cyclic.MonocyclicDoubleBondPolicy a.path.length 1 with
    | none => simp [readAxis?,hp] at read
    | some policy =>
      cases policy with
      | permanentlyOmit => simp [readAxis?,hp] at read
      | requireEZ =>
        have size := (BlueBookP93.Cyclic.monocyclicDoubleBondPolicy_eq_requireEZ_iff _ _).mp hp
        cases hl : order? m a.p a.q (a.path.length-2) with
        | none => simp [readAxis?,hp,hl] at read
        | some left =>
          obtain ⟨l,lo⟩ := left
          cases hr : order? m a.q a.p (a.path.length-2) with
          | none => simp [readAxis?,hp,hl,hr] at read
          | some right =>
            obtain ⟨r,ro⟩ := right
            refine ⟨a,l,lo,r,ro,axis_sound ha,by omega,order_sound hl,order_sound hr,?_⟩
            cases hc : Exocyclic.cisArm? (fun i => g.positions[i]?) a.p a.q l lo r ro with
            | none => simp [readAxis?,hp,hl,hr,hc] at read
            | some cis => cases cis <;> cases d <;> simp_all [readAxis?]

theorem readAxis_mirror (m : RawMolecule) (g : Geometry) (a : Axis) :
    readAxis? m (mirror g) a = readAxis? m g a := by
  unfold readAxis?
  simp only [Exocyclic.cis_mirror]

theorem reflection (m : RawMolecule) (g : SpatialConfiguration) :
    fromRaw? m ⟨g.positions.map CartesianPoint3.reflectX⟩ = fromRaw? m g := by
  let geom : Geometry := fun i => g.positions[i]?
  have coord : (fun i => (g.positions.map CartesianPoint3.reflectX)[i]?) = mirror geom := by
    funext i
    simp [geom,mirror]
  simp only [fromRaw?,List.length_map,coord,readAxis_mirror]
  rfl

end TetraStereo.Engine.RingEndocyclicReport

assert_kernel_only TetraStereo.Engine.RingEndocyclicReport.axis_sound
assert_kernel_only TetraStereo.Engine.RingEndocyclicReport.order_sound
assert_kernel_only TetraStereo.Engine.RingEndocyclicReport.reflection
assert_kernel_only TetraStereo.Engine.RingEndocyclicReport.Axis.cut_reachable
assert_kernel_only TetraStereo.Engine.RingEndocyclicReport.assigned_certificate
