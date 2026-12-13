import Mathlib.GroupTheory.GroupAction.Defs
import TetraStereo.KernelOnly

/-! # Recording a group action by shifts of labelled functions

A relabelling acts on the argument of the recorded function. The label
alphabet needs no action. Distinct relabellings may induce the same
permutation of states. We keep all such witnesses, including on tuples.
-/

namespace TetraStereo.Combinatorics.RegularStereoAction

variable {X B I : Type*} {G : Type*} [Group G]

/-- Left translation of coordinates, written explicitly to distinguish
it from a pointwise action on the alphabet. -/
def shift (g : G) (w : G → B) (h : G) : B := w (g⁻¹ * h)

theorem shift_one (w : G → B) : shift 1 w = w := by
  funext h
  simp [shift]

theorem shift_mul (g k : G) (w : G → B) :
    shift (g * k) w = shift g (shift k w) := by
  funext h
  simp only [shift, mul_inv_rev, mul_assoc]

variable (G) [MulAction G X]

/-- Coordinate `h` reports the label after applying the inverse relabelling. -/
def encode (label : X → B) (x : X) (h : G) : B := label (h⁻¹ • x)

theorem equivariant (label : X → B) (g : G) (x : X) :
    encode G label (g • x) = shift g (encode G label x) := by
  funext h
  simp only [shift, encode, mul_inv_rev, inv_inv, mul_smul]

/-- A coarse label works exactly when its translates together separate
points. There is no transitivity or faithfulness assumption. -/
theorem injective_iff (label : X → B) :
    Function.Injective (encode G label) ↔
      ∀ x y, (∀ g : G, label (g • x) = label (g • y)) → x = y := by
  constructor
  · intro inj x y same
    exact inj (funext fun h => same h⁻¹)
  · intro separate x y same
    apply separate x y
    intro g
    simpa only [encode, inv_inv] using congrFun same g⁻¹

/-- The identity coordinate alone suffices when the labels are injective. -/
theorem encode_injective {label : X → B} (inj : Function.Injective label) :
    Function.Injective (encode G label) := by
  apply (injective_iff G label).mpr
  intro x y same
  apply inj
  simpa only [one_smul] using same 1

/-- An explicit embedding into words indexed by the group. -/
def embedding (label : X → B) (inj : Function.Injective label) : X ↪ (G → B) :=
  ⟨encode G label, encode_injective G inj⟩

/-- On a single orbit one binary label suffices. It marks a chosen state
and reports whether the inverse relabelling brings the input there. -/
theorem marker_injective [DecidableEq X] (anchor : X)
    (transitive : ∀ x, x ∈ MulAction.orbit G anchor) :
    Function.Injective (encode G (fun x => decide (x = anchor))) := by
  intro x y same
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (transitive x)
  have at_g := congrFun same g
  have hit : g⁻¹ • y = anchor := by
    simpa [encode] using at_g.symm
  rw [← hit, smul_inv_smul]

/-- For each group element separately, matching the shifted words is
equivalent to transporting one state to the other. -/
theorem transporter_iff {label : X → B} (inj : Function.Injective (encode G label))
    (x y : X) (g : G) :
    shift g (encode G label x) = encode G label y ↔ g • x = y := by
  rw [← equivariant]
  exact inj.eq_iff

/-- The entire set of common correspondences survives encoding an ordered
tuple. Taking `I = Fin k` allows repeats and includes the empty tuple. -/
theorem tuple_transporters {label : X → B} (inj : Function.Injective (encode G label))
    (x y : I → X) :
    {g : G | ∀ i, shift g (encode G label (x i)) = encode G label (y i)} =
      {g : G | ∀ i, g • x i = y i} := by
  ext g
  exact forall_congr' fun i => transporter_iff G inj (x i) (y i) g

/-- The existential quantifier is outside the tuple index. Every entry
uses the same relabelling. -/
theorem tuple_orbit_iff {label : X → B} (inj : Function.Injective (encode G label))
    (x y : I → X) :
    (∃ g : G, ∀ i, shift g (encode G label (x i)) = encode G label (y i)) ↔
      ∃ g : G, ∀ i, g • x i = y i :=
  exists_congr fun g => forall_congr' fun i => transporter_iff G inj (x i) (y i) g

end TetraStereo.Combinatorics.RegularStereoAction

assert_kernel_only TetraStereo.Combinatorics.RegularStereoAction.shift_one
assert_kernel_only TetraStereo.Combinatorics.RegularStereoAction.shift_mul
assert_kernel_only TetraStereo.Combinatorics.RegularStereoAction.equivariant
assert_kernel_only TetraStereo.Combinatorics.RegularStereoAction.injective_iff
assert_kernel_only TetraStereo.Combinatorics.RegularStereoAction.encode_injective
assert_kernel_only TetraStereo.Combinatorics.RegularStereoAction.marker_injective
assert_kernel_only TetraStereo.Combinatorics.RegularStereoAction.transporter_iff
assert_kernel_only TetraStereo.Combinatorics.RegularStereoAction.tuple_transporters
assert_kernel_only TetraStereo.Combinatorics.RegularStereoAction.tuple_orbit_iff
