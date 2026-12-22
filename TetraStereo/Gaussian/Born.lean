import TetraStereo.Gaussian.Game
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic

/-! Derive the Bloch representation of all nine rates from the same
unit detector vectors and the same three preparation maps. -/
noncomputable section
open scoped ComplexConjugate
open GaussianNoise.Game
namespace GaussianNoise.Born
abbrev H := EuclideanSpace ℝ (Fin 3)

def vec (a d : ℝ) (z : ℂ) : H := !₂[a-d, 2*z.re, 2*z.im]

lemma sq (a d : ℝ) (z : ℂ) :
    ‖vec a d z‖^2 = (a-d)^2 + 4*‖z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
  simp [vec, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  ring

lemma scalar (a d b e : ℝ) (z w : ℂ) :
    inner ℝ (vec a d z) (vec b e w) =
    (a-d)*(b-e) + 4*(conj w * z).re := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, vec, dotProduct, Fin.sum_univ_succ]
  ring

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def signal (u v : W) := vec (‖u‖^2) (‖v‖^2) (inner ℂ u v)
def trace (u v : W) := ‖u‖^2 + ‖v‖^2
def ray (a b : ℂ) := vec (‖a‖^2) (‖b‖^2) (a * conj b)

lemma signal_le (u v : W) : ‖signal u v‖ ≤ trace u v := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) u v) 2
  have ht : 0 ≤ trace u v := add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) ht).mp
  unfold signal trace
  rw [sq]
  nlinarith

lemma ray_norm (a b : ℂ) (h : ‖a‖^2 + ‖b‖^2 = 1) : ‖ray a b‖^2 = 1 := by
  unfold ray
  rw [sq, norm_mul, RCLike.norm_conj]
  nlinarith [congrArg (fun t : ℝ => t^2) h]

lemma readout (u v : W) (a b : ℂ) (h : ‖a‖^2 + ‖b‖^2 = 1) :
    ‖a • u + b • v‖^2 = click (trace u v) (signal u v) (ray a b) := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, norm_smul, norm_smul]
  unfold click trace signal ray
  rw [scalar, map_mul (starRingEnd ℂ), starRingEnd_self_apply]
  change _ + 2 * (conj a * (b * inner ℂ u v)).re + _ = _
  rw [← mul_assoc (conj a) b]
  nlinarith [congrArg (fun x : ℝ => x * (‖u‖^2 + ‖v‖^2)) h]


def score (T U D : V →ₗ[ℂ] W) (x y z : V) : ℝ :=
  (6 + (‖T x‖^2 - ‖T y‖^2 - ‖T z‖^2) + (‖U y‖^2 - ‖U z‖^2 - ‖U x‖^2)
    + (‖D z‖^2 - ‖D x‖^2 - ‖D y‖^2)) / 9

/-- An orthonormal frame containing the first two cuts. In a Hilbert space
of dimension at least two it exists for any two lines, including equal ones.
The trace bounds permit mixed, subnormalized preparations and leakage. -/
def realization (A B C : Submodule ℂ V) (p : ℝ) : Prop :=
  ∃ (e f x y z : V) (T U D : V →ₗ[ℂ] V),
    A ⊔ B ≤ Submodule.span ℂ ({e,f} : Set V) ∧
    (∀ a b : ℂ, ‖a • e + b • f‖^2 = ‖a‖^2 + ‖b‖^2) ∧
    x ∈ A ∧ y ∈ B ∧ z ∈ C ∧ ‖x‖^2 = 1 ∧ ‖y‖^2 = 1 ∧ ‖z‖^2 = 1 ∧
    trace (T e) (T f) ≤ 1 ∧ trace (U e) (U f) ≤ 1 ∧ trace (D e) (D f) ≤ 1 ∧
    p = score T U D x y z

lemma project {e f x : V} (hx : x ∈ Submodule.span ℂ ({e,f} : Set V))
    (unit : ‖x‖^2 = 1) (frame : ∀ a b : ℂ, ‖a • e + b • f‖^2 = ‖a‖^2 + ‖b‖^2) :
    ∃ r : H, ‖r‖^2 = 1 ∧ ∀ T : V →ₗ[ℂ] V,
      ‖T x‖^2 = click (trace (T e) (T f)) (signal (T e) (T f)) r := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
  rw [frame] at unit
  refine ⟨ray a b, ray_norm a b unit, fun T => ?_⟩
  rw [map_add, map_smul, map_smul]
  exact readout _ _ _ _ unit

#print axioms signal_le
#print axioms ray_norm
#print axioms readout
#print axioms project
end GaussianNoise.Born
