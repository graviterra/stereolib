import TetraStereo.Combinatorics.UniversalMolClarSixPureResponse

/-! # Two calibrated Pauli moments on the entire disk

The three-site XYZ and four-site XXZZ words lie on the same
patch. Their signed responses give the two coherence coordinates
with no diagonal offset, also away from pure states.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

def test (b : Bool) : Reading := Six.probe (matrix (Circle.test b))

theorem calibrated (b : Bool) (u : ℂ) :
    test b (gram (Circle.ensemble u)) =
      -(if b then u.re else u.im) / (23 * 2^19) := by
  apply Complex.ofReal_injective
  rw [test,apply_probe,Complex.ofReal_div,Complex.ofReal_neg]
  cases b
  · push_cast
    exact Circle.xyz u
  push_cast
  exact Circle.xxzz u

theorem test_slopes (b : Bool) :
    test b (block 1 0 0) = 0 ∧ test b (block 0 1 0) = 0 ∧
    realSlope (test b) = (if b then -1 / (2^22) else 0) ∧
    imagSlope (test b) = (if b then 0 else -1 / (2^22)) := by
  have k (z : ℂ) := (response_circle (test b) z).symm.trans (calibrated b z)
  have a := k 0
  have x := k 1
  have y := k (-1)
  have i := k Complex.I
  clear k
  cases b <;> norm_num at a x y i ⊢ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,x,y,i]

theorem test_block (b : Bool) (x y : ℝ) (z : ℂ) :
    test b (block x y z) = -(if b then z.re else z.im) / (2^22) := by
  obtain ⟨a,t,u,v⟩ := test_slopes b
  rw [response,a,t,u,v]
  cases b <;> simp <;> ring

theorem test_read {r : ℕ} {A : Ens State r} {x y : ℝ} {z : ℂ}
    (h : gram A = block x y z) (b : Bool) :
    read A (matrix (Circle.test b)) = -((if b then z.re else z.im : ℝ) : ℂ) / (2^22) := by
  rw [←apply_probe,h,←show test b = Six.probe (matrix (Circle.test b)) from rfl,test_block]
  push_cast
  rfl

theorem test_equal {b : Bool} {x y : ℝ} {z w : ℂ} :
    test b (block x y z) = test b (block x y w) ↔
    (if b then z.re = w.re else z.im = w.im) := by
  rw [test_block,test_block,div_left_inj' (by norm_num),neg_inj]
  cases b <;> rfl

assert_kernel_only test_block
assert_kernel_only test_read
assert_kernel_only test_equal
end
end TetraStereo.Clar.Patch50.Rigidity
