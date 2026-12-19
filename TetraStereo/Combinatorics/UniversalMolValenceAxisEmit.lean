import TetraStereo.Combinatorics.UniversalMolValenceAxisWing

/-!
# One, two or three physical rows per fully marked axis

The source semantics demands a completion giving all four planar
readings. A second physical arm contributes one more check. A second
virtual arm contributes no atom or row. An axis marked at only one end
is unassigned, as for the two-arm compiler.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis
open HexagonStrip OneCenter Universal.Twist MolDirection
open MolQuery (PointMap Rows)

variable {n : ℕ}

def diagram (a b : Wing n) (g : Geometry) : List (Constraint (Fin n)) :=
  .alkene a.fst a.root b.root b.fst g ::
    ((b.snd.map fun t => Constraint.alkene a.fst a.root b.root t (opposite g)).toList ++
     (a.snd.map fun s => Constraint.alkene s a.root b.root b.fst (opposite g)).toList)

def emit (a b : Wing n) : List (Constraint (Fin n)) :=
  match a.up, b.up with
  | some x, some y => diagram a b (reading x y)
  | _, _ => []

def Bears (p : Fin n → V) (a b : Wing n) : Prop :=
  ∀ x y, a.up = some x → b.up = some y →
    Complete (reading x y) (p b.root-p a.root) (p a.fst-p a.root) (p b.fst-p b.root)
      (a.snd.map fun i => p i-p a.root) (b.snd.map fun i => p i-p b.root)

theorem diagram_iff (p : Fin n → V) (a b : Wing n) (g : Geometry) :
    (∀ c ∈ diagram a b g, c.Holds p) ↔
    Complete g (p b.root-p a.root) (p a.fst-p a.root) (p b.fst-p b.root)
      (a.snd.map fun i => p i-p a.root) (b.snd.map fun i => p i-p b.root) := by
  rw [complete_iff]
  cases ha : a.snd <;> cases hb : b.snd <;>
    simp [diagram,ha,hb,Constraint.Holds,Visible]

theorem emit_spec (p : Fin n → V) (a b : Wing n) :
    (∀ c ∈ emit a b, c.Holds p) ↔ Bears p a b := by
  cases ha : a.up <;> cases hb : b.up <;> simp [emit,Bears,ha,hb,diagram_iff]

theorem emit_size (a b : Wing n) : (emit a b).length ≤ 3 := by
  unfold emit
  split
  · cases ha : a.snd <;> cases hb : b.snd <;> simp [diagram,ha,hb]
  · simp

theorem emit_old (a b : End n) : emit (both a) (both b) = emitRows a b := by
  cases ha : a.up <;> cases hb : b.up <;> simp [emit,emitRows,both,ha,hb,diagram,triple]

assert_kernel_only diagram_iff
assert_kernel_only emit_spec
assert_kernel_only emit_size
assert_kernel_only emit_old

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis
