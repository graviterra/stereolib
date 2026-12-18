import TetraStereo.Combinatorics.UniversalMolClarReflections

/-! # Independent real changes of scale

First-stage data transform equivariantly under an arbitrary
diagonal real scaling. Moving two coordinates together singles
out the associated pair intensity in the quadratic term of the
total intensity.
-/
namespace TetraStereo.Clar.Comparison
open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section
variable {D : Type*} {a b : D → ℂ} {T : Finset (D × D)} {i j : D}

def scale (w : D → ℝ) (a : D → ℂ) : D → ℂ := fun i => (w i : ℂ) * a i
def weight (i j : D) (t : ℝ) (k : D) := if k = i ∨ k = j then t else 1
def stretch (i j : D) (t : ℝ) (a : D → ℂ) := scale (weight i j t) a

@[simp] theorem stretch_cancel (i j : D) {t : ℝ} (n : t ≠ 0) (a : D → ℂ) :
    stretch i j t (stretch i j t⁻¹ a) = a := by
  funext k
  simp only [stretch,scale,weight]
  split <;> simp [n]

@[simp] theorem stretch_inv (i j : D) {t : ℝ} (n : t ≠ 0) (a : D → ℂ) :
    stretch i j t⁻¹ (stretch i j t a) = a := by
  simpa using stretch_cancel i j (inv_ne_zero n) a

theorem scale_edge {a b c d : ℂ} (x : Complex.normSq a = Complex.normSq c)
    (y : Complex.normSq b = Complex.normSq d)
    (s : Complex.normSq (a+b) = Complex.normSq (c+d)) (t u : ℝ) :
    Complex.normSq (t*a+u*b) = Complex.normSq (t*c+u*d) := by
  rw [normSq_add,normSq_add,x,y] at s
  have re : (a * conj b).re = (c * conj d).re := by linarith
  rw [normSq_add,normSq_add]
  simp only [x,y,map_mul,conj_ofReal]
  rw [show (t:ℂ)*a*(u*conj b) = t*(u*(a*conj b)) by ring,
    show (t:ℂ)*c*(u*conj d) = t*(u*(c*conj d)) by ring]
  simp [re]

theorem Data.scale_by (h : Data T a b) (w : D → ℝ) :
    Data T (scale w a) (scale w b) := by
  exact ⟨fun i => by simp [scale,h.1],
    fun e he => scale_edge (h.1 _) (h.1 _) (h.2 e he) _ _⟩

theorem Data.pull (h : Data T (stretch i j t a) b) (n : t ≠ 0) :
    Data T a (stretch i j t⁻¹ b) := by
  have p : Data T (stretch i j t⁻¹ (stretch i j t a)) (stretch i j t⁻¹ b) :=
    h.scale_by _
  rwa [stretch_inv i j n] at p

theorem stretch_pair (i j : D) (t : ℝ) (a : D → ℂ) :
    stretch i j t a i + stretch i j t a j = t * (a i + a j) := by
  simp [stretch,scale,weight,mul_add]

theorem stretch_smul (i j : D) (t : ℝ) (u : ℂ) (a : D → ℂ) :
    stretch i j t (u • a) = u • stretch i j t a := by
  funext k
  simp [stretch,scale,mul_left_comm]

variable [Fintype D]

theorem stretch_sum (n : i ≠ j) (t : ℝ) (a : D → ℂ) :
    ∑ k, stretch i j t a k = (∑ k, a k) + (t-1:ℂ) * (a i + a j) := by
  have e (k) : stretch i j t a k = a k +
      ((if k = i then (t-1:ℂ) * a i else 0) + (if k = j then (t-1:ℂ) * a j else 0)) := by
    by_cases h : k = i
    · subst k; simp [stretch,scale,weight,n];ring
    by_cases g : k = j
    · subst k; simp [stretch,scale,weight,n.symm];ring
    simp [stretch,scale,weight,h,g]
  simp [e,sum_add_distrib,mul_add]

assert_kernel_only Data.pull
assert_kernel_only stretch_sum
end
end TetraStereo.Clar.Comparison
