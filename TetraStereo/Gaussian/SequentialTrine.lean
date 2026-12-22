import TetraStereo.Gaussian.Sequential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases

/-!
# The real trine

All entries are exact reals. The transition probabilities are traces of actual
projective measurement sequences. The integrated identities need only the stated
second moments. Gaussianity and independence are not assumptions of those identities.
-/

noncomputable section
open MeasureTheory
namespace GaussianNoise.Sequential.Trine

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := ℝ × ℝ

def axis : Fin 3 → Vec :=
  ![(1, 0), (-(1/2), Real.sqrt 3/2), (-(1/2), -Real.sqrt 3/2)]

def dot (a b : Vec) := a.1*b.1 + a.2*b.2

theorem trine_dot (i j : Fin 3) :
    dot (axis i) (axis j) = if i = j then 1 else -(1/2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases i <;> fin_cases j <;> norm_num [axis, dot] <;> linarith only [hs]

def spin (z u : ℝ) (a : Vec) : Mat :=
  !![z+u*a.1, u*a.2; u*a.2, z-u*a.1]

def tr (x : Mat) := (x 0 0 + x 1 1) / 2

def trace : Trace Mat where
  τ := {
    toFun := tr
    map_add' := by intros; simp [tr]; ring
    map_smul' := by intros; simp [tr]; ring }
  unit := by change tr 1 = 1; norm_num [tr]
  cyc := by
    intro x y
    change tr (x*y) = tr (y*x)
    simp [tr, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  pos := by
    intro x
    change 0 ≤ tr (star x * x)
    simp [tr, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
    linarith only [sq_nonneg (x 0 0), sq_nonneg (x 0 1), sq_nonneg (x 1 0), sq_nonneg (x 1 1)]

theorem spin_trace (z u : ℝ) (a : Vec) : tr (spin z u a) = z := by
  simp [tr, spin]

theorem spin_product (z u w v : ℝ) (a b : Vec) :
    tr (spin z u a * spin w v b) = z*w + u*v*dot a b := by
  simp [tr, spin, dot, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem spin_adjoint (z u : ℝ) (a : Vec) : star (spin z u a) = spin z u a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin]

theorem spin_square (u : ℝ) (a : Vec) :
    spin 0 u a * spin 0 u a = (u^2 * dot a a) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, dot, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def sgn (b : Bool) : ℝ := if b then 1 else -1

def line (i : Fin 3) (b : Bool) := spin (1/2) (sgn b / 2) (axis i)

theorem line_projection (i : Fin 3) (b : Bool) : Projection (line i b) := by
  refine ⟨spin_adjoint _ _ _, ?_⟩
  have hd : dot (axis i) (axis i) = 1 := by simp [trine_dot]
  have hs : (sgn b / 2)^2 = 1 / 4 := by cases b <;> norm_num [sgn]
  have h := spin_square (sgn b / 2) (axis i)
  rw [hs, hd, mul_one] at h
  have he : line i b = (1/2 : ℝ) • (1 : Mat) + spin 0 (sgn b / 2) (axis i) := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [line, spin]
    ring
  rw [he, add_mul, mul_add, mul_add, h]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  ext j k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem complementary (i : Fin 3) : line i true + line i false = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [line, sgn, spin] <;> ring

theorem half_rank (i : Fin 3) (b : Bool) : tr (line i b) = 1/2 :=
  spin_trace _ _ _

theorem disjoint {i j : Fin 3} (hij : i ≠ j) (e : Mat)
    (hi : line i true * e = e) (hj : line j true * e = e) : e = 0 := by
  let d : Vec := ((axis i).1 - (axis j).1, (axis i).2 - (axis j).2)
  have hd : dot d d = 3 := by
    have h₁ := trine_dot i i
    have h₂ := trine_dot j j
    have h₃ := trine_dot i j
    simp [hij, dot] at h₁ h₂ h₃
    dsimp [dot, d]
    linarith
  have hs : spin 0 (1/2) d = line i true - line j true := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [d, spin, line, sgn] <;> ring
  have h := spin_square (1/2) d
  rw [hd, hs] at h
  have hz := congrArg (fun x : Mat => x * e) h
  dsimp only at hz
  rw [mul_assoc, sub_mul _ _ e, hi, hj, sub_self, mul_zero, smul_mul_assoc, one_mul] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_left (by norm_num)

/-- Joint outcome probabilities, not probabilities conditioned on the first result. -/
theorem transitions {i j : Fin 3} (hij : i ≠ j) (b c : Bool) :
    tr (line i b * line j c * line i b) = if b = c then 1/8 else 3/8 := by
  have hl : tr (line i b * line j c * line i b) = tr (line i b * line j c) :=
    luders trace (line_projection i b) _
  rw [hl, line, line, spin_product, trine_dot, if_neg hij]
  cases b <;> cases c <;> norm_num [sgn]

theorem conditional {i j : Fin 3} (hij : i ≠ j) (b c : Bool) :
    tr (line i b * line j c * line i b) / tr (line i b) =
      if b = c then 1/4 else 3/4 := by
  rw [transitions hij, half_rank]
  split <;> norm_num

def X (z u : ℝ) (i : Fin 3) := spin (rho*z) (rho*u) (axis i)

theorem decomposition (z u : ℝ) (i : Fin 3) :
    X z u i = (rho*(z+u)) • line i true + (rho*(z-u)) • line i false := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [X, line, spin, sgn] <;> ring

theorem operator_sum (z u : ℝ) :
    X z u 0 + X z u 1 + X z u 2 = (3*rho*z) • (1 : Mat) := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [X, axis, spin] <;> ring

theorem fiber_product (z u : ℝ) (i j : Fin 3) :
    tr (X z u i * X z u j) = z^2 / 2 + (u^2 / 2) * (if i = j then 1 else -(1/2)) := by
  rw [X, X, spin_product, trine_dot]
  calc
    _ = rho^2 * (z^2 + u^2 * (if i = j then 1 else -(1/2))) := by ring
    _ = _ := by rw [rho_sq]; ring

theorem reference_product (z u : ℝ) (i : Fin 3) :
    tr (X z u i * (z • (1 : Mat))) = rho * z^2 := by
  rw [mul_smul_comm, mul_one]
  have h : tr (z • X z u i) = z * tr (X z u i) := by simp [tr]; ring
  rw [h, X, spin_trace]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z U : Ω → ℝ}

/-- Exact equality for every distinct pair, and unit second moment for i = j. -/
theorem attained (hZ : Integrable (fun ω => Z ω ^ 2) μ)
    (hU : Integrable (fun ω => U ω ^ 2) μ)
    (mz : ∫ ω, Z ω ^ 2 ∂μ = 1) (mu : ∫ ω, U ω ^ 2 ∂μ = 1) (i j : Fin 3) :
    ∫ ω, tr (X (Z ω) (U ω) i * X (Z ω) (U ω) j) ∂μ = if i = j then 1 else 1/4 := by
  simp_rw [fiber_product]
  rw [integral_add (hZ.div_const 2) ((hU.div_const 2).mul_const _),
    integral_mul_const, integral_div, integral_div, mz, mu]
  split <;> norm_num

theorem reference_attained (mz : ∫ ω, Z ω ^ 2 ∂μ = 1) (U : Ω → ℝ) (i : Fin 3) :
    ∫ ω, tr (X (Z ω) (U ω) i * (Z ω • (1 : Mat))) ∂μ = rho := by
  simp_rw [reference_product]
  rw [integral_const_mul, mz, mul_one]

#print axioms trine_dot
#print axioms spin_trace
#print axioms spin_product
#print axioms spin_adjoint
#print axioms spin_square
#print axioms line_projection
#print axioms complementary
#print axioms half_rank
#print axioms disjoint
#print axioms transitions
#print axioms conditional
#print axioms decomposition
#print axioms operator_sum
#print axioms fiber_product
#print axioms reference_product
#print axioms attained
#print axioms reference_attained

end GaussianNoise.Sequential.Trine
