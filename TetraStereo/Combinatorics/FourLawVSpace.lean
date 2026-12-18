import TetraStereo.Combinatorics.FourLawVPeak
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}

/-- Restrictions of quadratic polynomials to distinct rooted views.
Rank never counts several presentations of the same binary vector. -/
def tests (x : ZMod n → Bool) : Submodule ℝ (EuclideanSpace ℝ (blocks x)) where
  carrier := {v | ∃ f : Scalar n, Order raw 2 f ∧ ∀ b : blocks x, f b.val = v b}
  zero_mem' := ⟨fun _ => 0, (Order.const 0).raise (by decide),fun _ => rfl⟩
  add_mem' := by
    rintro v w ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨_,hf.add hg,fun i => congrArg₂ (· + ·) (ef i) (eg i)⟩
  smul_mem' := by
    rintro r v ⟨f,hf,ef⟩
    exact ⟨_,(Order.const r).mul hf,fun i => congrArg (r * ·) (ef i)⟩

def capacity (x : ZMod n → Bool) := Module.finrank ℝ (tests x)

theorem basis (x : ZMod n → Bool) :
    ∃ F : Fin (capacity x) → Scalar n, (∀ i, Order raw 2 (F i)) ∧
      ∀ i j, ∑ z ∈ blocks x, F i z * F j z = if i = j then 1 else 0 := by
  let B := stdOrthonormalBasis ℝ (tests x)
  have get (i : Fin (capacity x)) :
      ∃ f : Scalar n, Order raw 2 f ∧ ∀ b : blocks x, f b.val = (B i).val b :=
    (B i).property
  choose F o e using get
  refine ⟨F,o,fun i j => ?_⟩
  have a := orthonormal_iff_ite.mp B.orthonormal j i
  change inner ℝ (B j).val (B i).val = _ at a
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at a
  rw [← sum_coe_sort (blocks x)]
  simp only [e]
  simpa only [Pi.star_apply,star_trivial,eq_comm (a := j)] using a

assert_kernel_only basis

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
