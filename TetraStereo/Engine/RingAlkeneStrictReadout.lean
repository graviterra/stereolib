import TetraStereo.Engine.RingAlkeneExactGeometry
import TetraStereo.Engine.RingAlkeneReportSign

/-!
# An exact planar readout after the occurrence-based alkene reader

Given a successful four-ray report, a single Boolean evaluated at the
selected senior ligands suffices for the stricter planar question. The
ligands can then be discarded. The raw reporter and its policy are unchanged.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingAlkeneStrictReadout
open OneCenter RingAlkeneAuxiliary RingAlkeneReportSign RingAlkenePlanarity
open TetraStereo.Combinatorics.UniversalStereo

def geometry : AlkeneEZ → Geometry
  | .E => .E
  | .Z => .Z

def planar (g : SpatialConfiguration) (i j : Nat) (r : Report) : Bool :=
  decide (CartesianPoint3.rule3Coplanarity (point g (min i j)) (point g (max i j))
    (point g r.left.senior) (point g r.right.senior) = 0)

/-- An executable view that preserves the projected assignment and the extra bit.
The outer option records whether the upstream reader issued a report. -/
def view? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option (AlkeneEZ × Bool) :=
  (fromRaw? m g i j).map fun r => (r.ez, planar g i j r)

/-- Read only an exact planar assignment. An absent report and a failed
planarity test are equivalent for this narrower question. -/
def exact? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option AlkeneEZ :=
  (view? m g i j).bind fun v => if v.2 then some v.1 else none

def Holds (g : SpatialConfiguration) (i j : Nat) (r : Report) (a : AlkeneEZ) : Prop :=
  Constraint.Holds (placement (point g))
    (.alkene r.left.senior (min i j) (max i j) r.right.senior (geometry a))

/-- Success certifies the sign and validity of the four indices. In particular
the strict model can refuse the projected letter but cannot reverse it. -/
theorem selected_iff {m : RawMolecule} {g : SpatialConfiguration} {i j : Nat} {r : Report}
    (ok : fromRaw? m g i j = some r) (a : AlkeneEZ) :
    Holds g i j r a ↔ r.ez = a ∧ planar g i j r = true := by
  have sign := fromRaw_sign ok
  rw [Holds, strict_iff, rule3GeometryOfSpatialReferences?_eq_some_iff, planar, decide_eq_true_eq]
  unfold D at sign
  cases e : r.ez <;> cases a <;>
    simp [RationalRule3SpatialGeometry, geometry, tag, e] at sign ⊢ <;>
    simp [sign, le_of_lt sign]

/-- No input assumption. In particular, the supplied ligand order used in
the real predicate is extracted by the actual successful occurrence reader. -/
theorem exact_iff (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) (a : AlkeneEZ) :
    exact? m g i j = some a ↔ ∃ r, fromRaw? m g i j = some r ∧ Holds g i j r a := by
  cases h : fromRaw? m g i j with
  | none => simp [exact?, view?, h]
  | some r =>
    simp [exact?, view?, h]
    rw [selected_iff h]
    cases planar g i j r <;> simp

/-- Within a projected answer, an exact determination recovers the bit. -/
theorem bit_iff {m : RawMolecule} {g : SpatialConfiguration} {i j : Nat} {r : Report}
    (ok : fromRaw? m g i j = some r) :
    planar g i j r = true ↔ Holds g i j r r.ez := by simp [selected_iff ok]

/-- Equality of the compact view means equality of both answer predicates.
No distinction between senior identities remains after the two questions. -/
theorem view_eq_iff (m n : RawMolecule) (g h : SpatialConfiguration) (i j k l : Nat) :
    view? m g i j = view? n h k l ↔
      ((fromRaw? m g i j).map Report.ez = (fromRaw? n h k l).map Report.ez ∧
        ∀ a, (∃ r, fromRaw? m g i j = some r ∧ Holds g i j r a) ↔
             (∃ r, fromRaw? n h k l = some r ∧ Holds h k l r a)) := by
  simp only [← exact_iff]
  cases u : fromRaw? m g i j <;> cases v : fromRaw? n h k l
  · simp [view?, exact?, u, v]
  · simp [view?, u, v]
  · simp [view?, u, v]
  rename_i r s
  simp only [exact?, view?, u, v, Option.map_some, Option.bind_some]
  cases planar g i j r <;> cases planar h k l s <;> simp

assert_kernel_only selected_iff
assert_kernel_only exact_iff
assert_kernel_only bit_iff
assert_kernel_only view_eq_iff

end TetraStereo.Engine.RingAlkeneStrictReadout
