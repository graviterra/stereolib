import TetraStereo.Combinatorics.UniversalMolClarSixPureSharp
import TetraStereo.Combinatorics.UniversalMolClarSixPool

/-! # Compression of arbitrary real queries to the exceptional plane

At fixed Z the only two coefficients that matter are the responses
to the real and imaginary off-diagonal directions.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

abbrev Reading := Obs State →ₗ[ℝ] ℝ

def realSlope (L : Reading) := L (block 0 0 1)
def imagSlope (L : Reading) := L (block 0 0 Complex.I)

theorem decompose (x y : ℝ) (z : ℂ) :
    block x y z = x • block 1 0 0 + y • block 0 1 0 +
      z.re • block 0 0 1 + z.im • block 0 0 Complex.I := by
  funext s t
  simp only [block,Pi.add_apply,Pi.smul_apply,←Complex.coe_smul,smul_eq_mul,
    Complex.ofReal_one,Complex.ofReal_zero,map_zero,map_one,Complex.conj_I,zero_mul,one_mul,
    add_zero,zero_add]
  have e := Complex.re_add_im z
  have f := congrArg conj e
  rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I] at f
  linear_combination -(root s * branch t) * e - (branch s * root t) * f

theorem response (L : Reading) (x y : ℝ) (z : ℂ) :
    L (block x y z) =
      x * L (block 1 0 0) + y * L (block 0 1 0) +
      z.re * realSlope L + z.im * imagSlope L := by
  rw [decompose]
  simp only [map_add,map_smul,smul_eq_mul,realSlope,imagSlope]

theorem response_iff (L : Reading) (x y : ℝ) (z w : ℂ) :
    L (block x y z) = L (block x y w) ↔
    z.re * realSlope L + z.im * imagSlope L =
      w.re * realSlope L + w.im * imagSlope L := by
  rw [response,response L _ _ w,add_assoc (_ + _),add_assoc (_ + _),add_right_inj]

theorem circle_gram (u : ℂ) :
    gram (Circle.ensemble u) =
      block (8/23) (8/23 * Complex.normSq u) (8/23 * u) := by
  have m : Complex.normSq Circle.normalize = 8 / 23 := by rw [Circle.normalize_norm];norm_num
  rw [Circle.ensemble,circle,state_gram,map_mul,m,←mul_assoc,←Complex.normSq_eq_conj_mul_self,m]
  norm_num

theorem response_circle (L : Reading) (u : ℂ) :
    L (gram (Circle.ensemble u)) = (8/23) * (L (block 1 0 0) +
      Complex.normSq u * L (block 0 1 0) + u.re * realSlope L + u.im * imagSlope L) := by
  rw [circle_gram,response]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

assert_kernel_only response_iff
assert_kernel_only circle_gram
assert_kernel_only response_circle
end
end TetraStereo.Clar.Patch50.Rigidity
