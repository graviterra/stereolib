import TetraStereo.Gaussian.TensorDetectionMoment
import TetraStereo.Gaussian.TensorDetectionCoordinates
import Mathlib.LinearAlgebra.StdBasis

/-!
# Graviterra — the operator moment determines the projector law

For each symmetric idempotent array, form its linear action and tensor
that map. The expected operator is specified by its entries in the tensor
basis, with uniqueness against all endomorphisms. Consequently the recovery
result applies to an observation in the actual endomorphism space.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory Filter Module
universe v
variable {I : Type v} [Fintype I] {s : Finset (Projection I)} {n : ℕ}

def act (p : Projection I) : Module.End ℝ (I → ℝ) where
  toFun v i := ∑ j, p.val i j * v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem act_basis (p : Projection I) (a b : I) :
    act p (Pi.basisFun ℝ I b) a = p.val a b := by
  classical
  change ∑ j, p.val a j * (Pi.basisFun ℝ I b) j = p.val a b
  rw [Finset.sum_eq_single b]
  · simp
  · exact fun j _ hj => by simp [hj]
  exact fun hb => (hb (Finset.mem_univ b)).elim

theorem act_idempotent (p : Projection I) (v : I → ℝ) :
    act p (act p v) = act p v := by
  funext i
  change ∑ j, p.val i j * (∑ k, p.val j k * v k) = ∑ k, p.val i k * v k
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul,p.property.2]

abbrev Space (I : Type v) (n : ℕ) := Tensor ℝ (I → ℝ) (Fin n)

def action (n : ℕ) (p : Projection I) : Module.End ℝ (Space I n) :=
  tensorMap (Fin n) (act p)

theorem action_idempotent (p : Projection I) (t : Space I n) :
    action n p (action n p t) = action n p t := by
  have eq : (action n p).comp (action n p) = action n p := by
    apply TensorDetection.ext
    intro x
    rw [LinearMap.comp_apply,action,tensorMap_word,tensorMap_word]
    exact congrArg (word ℝ) (funext fun i => act_idempotent p (x i))
  exact LinearMap.congr_fun eq t

theorem action_entries (p : Projection I) (a b : Fin n → I) :
    entries (Pi.basisFun ℝ I) (action n p) a b = ∏ j, p.val (a j) (b j) := by
  change coeff _ a (action n p (letter _ b)) = _
  rw [coeff,action,letter,tensorMap_word,product_word]
  simp only [Basis.coord_apply,Pi.basisFun_repr,Function.comp_apply,act_basis]

def expected (μ : Measure (Projection I)) (n : ℕ) : Module.End ℝ (Space I n) :=
  operator (Pi.basisFun ℝ I) (moment μ n)

theorem expected_entries (μ : Measure (Projection I)) (a b : Fin n → I) :
    entries (Pi.basisFun ℝ I) (expected μ n) a b =
      ∫ p, entries (Pi.basisFun ℝ I) (action n p) a b ∂μ := by
  rw [expected,entries_operator]
  simp_rw [action_entries]
  rfl

theorem expected_unique (μ : Measure (Projection I)) (T : Module.End ℝ (Space I n))
    (h : ∀ a b, entries (Pi.basisFun ℝ I) T a b =
      ∫ p, entries (Pi.basisFun ℝ I) (action n p) a b ∂μ) : T = expected μ n := by
  have eq : entries (Pi.basisFun ℝ I) T = entries (Pi.basisFun ℝ I) (expected μ n) :=
    Matrix.ext fun a b => (h a b).trans (expected_entries μ a b).symm
  rw [← operator_entries (Pi.basisFun ℝ I) T,eq,operator_entries]

theorem operator_recovery {μ ν : Measure (Projection I)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (support : ∀ᵐ x ∂μ, x ∈ s) (size : s.card ≤ n)
    (h : expected μ n = expected ν n) : μ = ν := by
  apply recover support size
  rw [← entries_operator (Pi.basisFun ℝ I) (moment μ n),
    ← entries_operator (Pi.basisFun ℝ I) (moment ν n)]
  exact congrArg (entries (Pi.basisFun ℝ I)) h

end Graviterra.TensorDetection.Law.Projection

#print axioms Graviterra.TensorDetection.Law.Projection.action_idempotent
#print axioms Graviterra.TensorDetection.Law.Projection.action_entries
#print axioms Graviterra.TensorDetection.Law.Projection.expected_entries
#print axioms Graviterra.TensorDetection.Law.Projection.expected_unique
#print axioms Graviterra.TensorDetection.Law.Projection.operator_recovery
