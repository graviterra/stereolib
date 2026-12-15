import TetraStereo.Combinatorics.UniversalEnergyRings
import TetraStereo.Combinatorics.UniversalShapeFourMinima

/-!
# Proper-motion invariance and local minima of labelled rings

Every hard and target template is invariant under proper rigid motion.
The additional hypotheses concern the supplied potential and, in the
short presentation only, the chosen angle at candidate centres.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Rings

open UniversalStereo HexagonCage HexagonStrip Set Filter Topology
open scoped InnerProductSpace

variable {I : Type}

private theorem normals (u v w : V) :
    ⟪cp u v,cp u w⟫_ℝ = ⟪u,u⟫_ℝ * ⟪v,w⟫_ℝ - ⟪u,w⟫_ℝ * ⟪v,u⟫_ℝ := by
  simp only [PiLp.inner_apply]
  simp [cp,Fin.sum_univ_succ]
  ring

private theorem meets_iff (R : V ≃ₗᵢ[ℝ] V) (u v w : V) :
    meets (R u) (R v) (R w) ↔ meets u v w := by
  simp only [meets,← map_smul,← map_add,R.injective.eq_iff]

theorem constraint_motion {p q : I → V} (m : Proper p q) (t : Constraint I) :
    t.Holds p ↔ t.Holds q := by
  obtain ⟨R,b,d,e⟩ := m
  have diff (i j : I) : q i - q j = R (p i - p j) := by
    rw [← e,← e,add_sub_add_right_eq_sub,map_sub]
  cases t <;> simp only [Constraint.Holds,Bend,alkene_iff,separated_iff,diff,normals,
    meets_iff,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map,d]

theorem realizes_motion {p q : I → V} (m : Proper p q) (cs : List (Constraint I)) :
    Realizes cs p ↔ Realizes cs q := by
  have inj : Function.Injective p ↔ Function.Injective q := by
    obtain ⟨R,b,_,e⟩ := m
    have eq (i j : I) : q i = q j ↔ p i = p j := by
      rw [← e,← e,add_left_inj,R.injective.eq_iff]
    simp only [Function.Injective,eq]
  simp only [Realizes,inj,constraint_motion m]

abbrev Point (I : Type) := UniversalStereo.Coord I → ℝ

/-- Invariance is needed only where the hard geometry permits evaluation.
The potential may be a partial function. -/
structure Invariant (cs : List (Constraint I)) (p : Potential (UniversalStereo.Coord I)) : Prop where
  defined : ∀ x y : Point I, Proper (decode x) (decode y) →
    Realizes cs (decode x) → (p.Defined x ↔ p.Defined y)
  value : ∀ x y : Point I, Proper (decode x) (decode y) →
    admissible cs p x → p.val x = p.val y

theorem Invariant.hard {cs : List (Constraint I)} {p : Potential (UniversalStereo.Coord I)}
    (inv : Invariant cs p) (x y : Point I) (h : Proper (decode x) (decode y)) :
    admissible cs p x ↔ admissible cs p y := by
  unfold admissible
  rw [← realizes_motion h]
  exact and_congr_right (inv.defined x y h)

def Good (cs ts : List (Constraint I)) (p : Potential (UniversalStereo.Coord I)) : Chart I → Prop
  | none => True
  | some (a,b,c) => ∀ x, admissible cs p x → wanted ts x → angleOK a b c (decode x)

variable [DecidableEq I] (atoms : List I) (cs ts : List (Constraint I))
  (p : Potential (UniversalStereo.Coord I)) (chart : Chart I)
  (full : ∀ i, i ∈ atoms) (inv : Invariant cs p) (good : Good cs ts p chart)

include full inv good

theorem local_iff : (solveM atoms cs ts p chart .localMin).out = true ↔
    ∃ x, admissible cs p x ∧ wanted ts x ∧ IsLocalMinOn p.val {y | admissible cs p y} x := by
  rw [solveM_out,solve_iff _ _ _ _ _ _ full]
  rcases chart with _|⟨a,b,c⟩
  · exact shape_local_iff atoms full _ _ _ inv.hard inv.value
  exact shape4_local_iff atoms full a b c _ _ _ inv.hard inv.value good

theorem strict_iff : (solveM atoms cs ts p chart .strictShapeMin).out = true ↔
    ∃ x, admissible cs p x ∧ wanted ts x ∧ IsLocalMinOn p.val {y | admissible cs p y} x ∧
      ∀ᶠ y in 𝓝[{y | admissible cs p y}] x, p.val x = p.val y →
        Proper (decode x) (decode y) := by
  rw [solveM_out,solve_iff _ _ _ _ _ _ full]
  rcases chart with _|⟨a,b,c⟩
  · exact shape_strict_iff atoms full _ _ _ inv.hard inv.value
  exact shape4_strict_iff atoms full a b c _ _ _ inv.hard inv.value good

assert_kernel_only constraint_motion
assert_kernel_only realizes_motion
assert_kernel_only Invariant.hard
assert_kernel_only local_iff
assert_kernel_only strict_iff

end TetraStereo.Combinatorics.Universal.Energy.Rings
