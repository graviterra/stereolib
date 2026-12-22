import TetraStereo.Gaussian.PrimaryOrbitField
import TetraStereo.Gaussian.PrimaryGrouping

/-!
# Graviterra — coefficient rows of a fixed label on the orbit graph

For an old system of equations, substitution of the actual orbit gives
the coefficient rows in the residual field. Their linear span has
exactly the same solutions. Hence the only numerical input on fixed
labels is the free-coordinate rank calculation on the two sides of
this substitution. The row map and the finite grouping are derived.
-/

noncomputable section
namespace Graviterra.Primary.Chain.OrbitField
open LinearMap Companion Minimum MeasureTheory

variable {K V F J : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V] {T : Module.End K V} {G : Submodule K V}
  (D : OrbitField T G F) [Fintype J] {n : ℕ}

def rows (S : Submodule K (J → Fin (n+1) → K)) : Rows (D.coeff n) K J where
  old := S
  new := Submodule.span F (compress (D.coeff n) '' (S : Set (J → Fin (n+1) → K)))
  maps v hv := Submodule.subset_span ⟨v,hv,rfl⟩

def evaluate (u : J → F) (y : J → G) := ∑ j, D.rep (u j) (y j)

theorem substitute (v : J → Fin (n+1) → K) (y : J → G) :
    (D.evaluate (compress (D.coeff n) v) y).val =
      ∑ j, ∑ i, v j i • orbit T n (y j).val i := by
  simp only [evaluate,compress,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,D.orbit_eq]

theorem solutions (S : Submodule K (J → Fin (n+1) → K)) (y : J → G) :
    (∀ v ∈ S, (∑ j, ∑ i, v j i • orbit T n (y j).val i) = 0) ↔
      ∀ u ∈ (D.rows S).new, D.evaluate u y = 0 := by
  constructor
  · intro h u hu
    simp only [rows] at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v,hv,rfl⟩ := hu
      exact Subtype.ext ((D.substitute v y).trans (h v hv))
    | zero => simp [evaluate]
    | add u w _ _ hu hw =>
      have e : D.evaluate (u+w) y = D.evaluate u y + D.evaluate w y := by
        simp only [evaluate,Pi.add_apply,map_add,add_apply,Finset.sum_add_distrib]
      rw [e,hu,hw,add_zero]
    | smul c u _ hu =>
      have e : D.evaluate (c • u) y = D.rep c (D.evaluate u y) := by
        simp only [evaluate,Pi.smul_apply,smul_eq_mul,map_mul,Module.End.mul_apply,map_sum]
      rw [e,hu,map_zero]
  intro h v hv
  exact (D.substitute v y).symm.trans (congrArg Subtype.val (h _ ((D.rows S).maps v hv)))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The rank functions on invariant labels can come from any measurable
free-coordinate model of the equations, with arbitrary density. -/
def mixture (S : X → Submodule K (J → Fin (n+1) → K)) (m : Density μ)
    (meas : ∀ v, MeasurableSet {x | (D.rows (S x)).key = v})
    {M C : ℝ} (old : M = ∫ x, (D.rows (S x)).oldFree * m.val x ∂μ)
    (substituted : C = ∫ x, (D.rows (S x)).newFree * m.val x ∂μ) :
    Mixture (D.coeff n) K J M C := by
  subst M C
  exact Rows.group (fun x => D.rows (S x)) m meas

end Graviterra.Primary.Chain.OrbitField

#print axioms Graviterra.Primary.Chain.OrbitField.substitute
#print axioms Graviterra.Primary.Chain.OrbitField.solutions
#print axioms Graviterra.Primary.Chain.OrbitField.mixture
