import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuWave

/-! # Arbitrary rank-one tests on conjugate rivals
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {H : Type*} [Fintype H]

def projection (b f : H → ℂ) := ∑ t, b t * f t
def score (b f : H → ℂ) := Complex.normSq (projection b f)

def row (b : H → ℂ) : Obs H := fun s t => conj (b s) * b t
def readout (b : H → ℂ) := Six.probe (row b)

theorem projected (b f : H → ℂ) :
    pair (gram (vector f)) (row b) = (score b f : ℂ) := by
  simp only [Quantum.pair,row,gram,vector,Fintype.sum_unique,score,projection,
    Complex.normSq_eq_conj_mul_self,map_sum,map_mul,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem readout_score (b f : H → ℂ) : readout b (gram (vector f)) = score b f := by
  change (pair (gram (vector f)) (row b)).re = _
  rw [projected,Complex.ofReal_re]

theorem distinct {f g : H → ℂ} (a : energy (vector f) = 1)
    (t : form f g eye = 0) : gram (vector f) ≠ gram (vector g) := by
  let b (x) := conj (f x)
  have c : projection b f = 1 := by
    rw [projection,←form_eye,←read_vector,read_energy,a,Complex.ofReal_one]
  have d : projection b g = 0 := by rw [projection,←form_eye,t]
  intro e
  have u := congrArg (readout b) e
  rw [readout_score,readout_score,score,score,c,d,map_one,map_zero] at u
  exact one_ne_zero u

def component (b : H → ℂ) (i : Bool) : RVec H →ₗ[ℝ] ℝ :=
  against fun t => if i then (b t).im else (b t).re

theorem component_zero {b : H → ℂ} {x : RVec H} (e : ∀ i, component b i x = 0) :
    (∑ t, b t * x t) = 0 := by
  have u := e false
  have v := e true
  apply Complex.ext
  · simpa [Complex.re_sum,component,against] using u
  simpa [Complex.im_sum,component,against] using v

theorem invisible {b : H → ℂ} {x y : RVec H} (e : ∀ i, component b i x = 0) :
    score b (wave x y) = score b (wave x (-y)) := by
  have h : projection b (wave x (-y)) = -projection b (wave x y) := by
    simp only [projection,wave_eq,mul_add,sum_add_distrib,component_zero e,zero_add,
      Pi.neg_apply,Complex.ofReal_neg,mul_neg,sum_neg_distrib]
  rw [score,score,h,Complex.normSq_neg]

assert_kernel_only readout_score
assert_kernel_only distinct
assert_kernel_only invisible
end
end TetraStereo.Clar.Six.Menu
