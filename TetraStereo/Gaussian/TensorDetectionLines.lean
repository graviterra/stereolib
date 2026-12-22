import TetraStereo.Gaussian.TensorDetectionProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-!
# Graviterra — a rational curve of projectors

Fix any two distinct coordinate positions. Project onto the line
through the vector with coefficients 1 and t there, zero elsewhere.
Every product of n entries has one common denominator and numerator
a scalar multiple of a monomial of degree at most 2n.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open Function
universe v
variable {I : Type v} [DecidableEq I] [Fintype I] (u v : I)

def direction (t : ℝ) (i : I) := if i = u then 1 else if i = v then t else 0

variable {u v}

theorem length_sq (h : u ≠ v) (t : ℝ) :
    ∑ i, (direction u v t i)^2 = 1 + t^2 := by
  have eq (i : I) : (direction u v t i)^2 =
      (if i = u then (1 : ℝ) else 0) + (if i = v then t^2 else 0) := by
    by_cases hu : i = u
    · simp [direction,hu,h]
    by_cases hv : i = v <;> simp [direction,hu,hv,Ne.symm h]
  simp_rw [eq,Finset.sum_add_distrib]
  simp

theorem denom (t : ℝ) : 1 + t^2 ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)).ne'

def line (h : u ≠ v) (t : ℝ) : Projection I := by
  let d := direction u v t
  let c := 1 + t^2
  refine ⟨fun i j => d i * d j / c, fun i j => congrArg (· / c) (mul_comm (d i) (d j)),?_⟩
  intro i j
  have a (k : I) :
      d i * d k / c * (d k * d j / c) = (d i * d j / c / c) * (d k)^2 := by ring
  simp_rw [a,← Finset.mul_sum]
  have e : ∑ k, (d k)^2 = c := length_sq h t
  rw [e,div_mul_cancel₀ _ (show c ≠ 0 from denom t)]

theorem line_trace (h : u ≠ v) (t : ℝ) :
    (line h t).val u u + (line h t).val v v = 1 := by
  change direction u v t u * direction u v t u / (1 + t^2) +
    direction u v t v * direction u v t v / (1 + t^2) = 1
  simp only [direction,if_true,if_neg (Ne.symm h),one_pow,← add_div,← sq]
  exact div_self (denom t)

theorem line_injective (h : u ≠ v) : Injective (line h) := by
  have slope (t : ℝ) : (line h t).val u v / (line h t).val u u = t := by
    change (direction u v t u * direction u v t v / (1+t^2)) /
      (direction u v t u * direction u v t u / (1+t^2)) = t
    simp only [direction,if_true,if_neg (Ne.symm h),one_mul]
    field_simp [denom t]
  exact LeftInverse.injective (g := fun p : Projection I => p.val u v / p.val u u) slope

omit [Fintype I] in
theorem direction_monomial (u v i : I) :
    ∃ (c : ℝ) (k : ℕ), k ≤ 1 ∧ ∀ t, direction u v t i = c * t^k := by
  by_cases hu : i = u
  · exact ⟨1,0,by decide, fun t => by simp [direction,hu]⟩
  by_cases hv : i = v
  · exact ⟨1,1,by decide, fun t => by rw [direction,if_neg hu,if_pos hv,one_mul,pow_one]⟩
  exact ⟨0,0,by decide, fun t => by simp [direction,hu,hv]⟩

theorem line_monomial (h : u ≠ v) {n : ℕ} (a b : Fin n → I) :
    ∃ (c : ℝ) (k : ℕ), k ≤ 2*n ∧ ∀ t,
      (∏ j, (line h t).val (a j) (b j)) = c * (t^k / (1+t^2)^n) := by
  induction n with
  | zero => exact ⟨1,0,le_rfl,fun t => by simp⟩
  | succ n ih =>
    obtain ⟨c,k,hk,e⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
    obtain ⟨d,r,hr,f⟩ := direction_monomial u v (a 0)
    obtain ⟨l,s,hs,g⟩ := direction_monomial u v (b 0)
    refine ⟨d*l*c,r+s+k,by omega,?_⟩
    intro t
    rw [Fin.prod_univ_succ,e]
    change (direction u v t (a 0) * direction u v t (b 0) / (1+t^2)) * _ = _
    rw [f,g,pow_add,pow_add,pow_succ]
    field_simp [denom t]
    ring

end Graviterra.TensorDetection.Law.Projection

#print axioms Graviterra.TensorDetection.Law.Projection.line
#print axioms Graviterra.TensorDetection.Law.Projection.line_injective
#print axioms Graviterra.TensorDetection.Law.Projection.line_monomial
