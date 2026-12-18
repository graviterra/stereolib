import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TetraStereo.Combinatorics.UniversalMolClarSupportBalanced

/-! # Extracting exact spin constraints from SU(2) symmetry

A diagonal rotation chosen separately for each nonzero magnetization
would negate the amplitude on that word. Invariance excludes it. The
same argument in the common X basis yields the collective equation.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
def zPhase (t : ℂ) : Obs Bool :=
  fun u v => if u = v then Complex.exp (parity u * t) else 0

theorem phase_det (t : ℂ) : det (zPhase t) = 1 := by
  simp [det,zPhase,parity,← Complex.exp_add]

theorem phase_ortho (t : ℂ) (h : conj t = -t) : Ortho (zPhase t) 1 := by
  refine ⟨one_ne_zero,?_⟩
  funext i j
  cases i <;> cases j <;>
    simp [zPhase,pull,form,eye,scaled,parity,← Complex.exp_conj,h,← Complex.exp_add]

variable {V : Type*} [Fintype V] {f : Spin V → ℂ}

omit [Fintype V] in
theorem charge_real (S : Finset V) (x : Spin V) : conj (charge S x) = charge S x := by
  simp [charge,parity,apply_ite]

theorem zPhase_diag (t : ℂ) (x : Spin V) :
    power V (zPhase t) x x = Complex.exp (charge univ x * t) := by
  simp [power,tens,zPhase,charge,sum_mul,Complex.exp_sum]

theorem zPhase_cross (t : ℂ) {x y : Spin V} (h : y ≠ x) : power V (zPhase t) y x = 0 := by
  obtain ⟨i,e⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (if_neg e)

variable [DecidableEq V]

theorem zPhase_apply (t : ℂ) (f : Spin V → ℂ) (x : Spin V) :
    lift (power V (zPhase t)) f x = f x * Complex.exp (charge univ x * t) := by
  rw [lift,sum_eq_single_of_mem x (mem_univ _),zPhase_diag]
  exact fun y _ h => by rw [zPhase_cross t h,mul_zero]

theorem Invariant.balanced (h : Invariant f) : Balanced univ f := by
  intro x n
  by_contra e
  let t := (Real.pi * Complex.I) / charge univ x
  have c : conj t = -t := by
    unfold t
    rw [map_div₀,map_mul,charge_real,Complex.conj_ofReal,
      Complex.conj_I,mul_neg,neg_div]
  have k : charge univ x * t = Real.pi * Complex.I := mul_div_cancel₀ _ e
  have eq := congrFun (h _ (phase_det t) (phase_ortho t c)) x
  rw [zPhase_apply,k,Complex.exp_pi_mul_I,mul_neg_one] at eq
  exact n (add_self_eq_zero.mp (neg_eq_iff_add_eq_zero.mp eq))

theorem Invariant.regular (h : Invariant f) : Regular univ f := by
  refine ⟨fun x y e => congrArg f (funext fun j => e j (mem_univ _)),h.balanced,
    collective_iff.mpr ?_⟩
  intro x n
  rw [inX,h _ gate_det gate_ortho] at n
  exact h.balanced x n

assert_kernel_only phase_ortho
assert_kernel_only Invariant.balanced
assert_kernel_only Invariant.regular
end
end TetraStereo.Clar.Support
