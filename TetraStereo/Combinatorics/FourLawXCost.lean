import TetraStereo.Combinatorics.FourLawXRotation

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

def ComplexCost (k : ℕ) (F : Word p → ℂ) :=
  Order raw k (fun w => (F w).re) ∧ Order raw k (fun w => (F w).im)

variable {F G : Word p → ℂ} {i j : ℕ}

omit [Fact p.Prime] in
theorem combine (f : ComplexCost i F) (g : ComplexCost j G) :
    ComplexCost (i+j) (fun w => F w * G w) := by
  unfold ComplexCost
  simp only [Complex.mul_re,Complex.mul_im]
  exact ⟨(f.1.mul g.1).sub (f.2.mul g.2),(f.1.mul g.2).add (f.2.mul g.1)⟩

theorem linear (a : ZMod p) (z : ℂ) :
    ComplexCost 1 (component a z) := by
  have re (w : Word p) :
      (component a z w).re = ∑ j ∈ range (p-1), (z^j).re * raw (a^j) w := by
    simp [expand_component,Complex.re_sum]
  have im (w : Word p) :
      (component a z w).im = ∑ j ∈ range (p-1), (z^j).im * raw (a^j) w := by
    simp [expand_component,Complex.im_sum]
  unfold ComplexCost
  simp_rw [re,im]
  exact ⟨Order.sum' _ (f := fun j w => (z^j).re * raw (a^j) w)
    (fun _ => (Order.const _).mul (.point _)),
    Order.sum' _ (f := fun j w => (z^j).im * raw (a^j) w)
    (fun _ => (Order.const _).mul (.point _))⟩

theorem quadratic (x : Word p) (a : ZMod p) (z : ℂ) (u v : ℕ) :
    Order raw 2 (fun w => (splitTerm x a z u v w).re) := by
  let r := (component a (z^u) x * component a (z^v) x)⁻¹
  have h : ComplexCost 0 (fun _ : Word p => r) := ⟨.const _,.const _⟩
  simp only [splitTerm,div_eq_mul_inv]
  exact (combine (combine (linear a (z^u)) (linear a (z^v))) h).1

assert_kernel_only quadratic

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
