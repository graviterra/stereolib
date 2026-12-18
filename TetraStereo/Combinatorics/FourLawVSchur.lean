import TetraStereo.Combinatorics.FourLawVResidual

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

variable {A I : Type}

def positive (B : Finset A) (K : A → A → ℝ) :=
  ∀ w : A → ℝ, 0 ≤ ∑ b ∈ B, ∑ z ∈ B, w b * w z * K b z

theorem base (B : Finset A) : positive B (fun _ _ => 1) := by
  intro w
  simp only [mul_one,← mul_sum,← sum_mul]
  exact mul_self_nonneg _

theorem schur {B : Finset A} {K Q : A → A → ℝ} (D : Finset I) (F : A → I → ℝ)
    (e : ∀ b ∈ B, ∀ z ∈ B, ∑ i ∈ D, F b i * F z i = Q b z)
    (h : positive B K) : positive B (fun b z => Q b z * K b z) := by
  intro w
  have eq : ∑ b ∈ B, ∑ z ∈ B, w b * w z * (Q b z * K b z) =
      ∑ i ∈ D, ∑ b ∈ B, ∑ z ∈ B, w b * F b i * (w z * F z i) * K b z := by
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun z hz => ?_
    rw [← e b hb z hz,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact sum_nonneg (fun i _ => h (fun b => w b * F b i))

theorem loss {P : MatrixK n}
    (e : ∀ b ∈ blocks x, ∀ z ∈ blocks x,
        ∑ a ∈ blocks x, resid P b a * resid P z a = resid P b z) (t : ℝ) :
    0 ≤ ∑ b ∈ blocks x, ∑ z ∈ blocks x, (spread x t - missing b z) * resid P b z ^ 2 := by
  have h := schur (blocks x) (resid P) e (base (blocks x))
  have k := schur (blocks x) (resid P) e h
  have a := schur (Q := fun b z => spread x t - missing b z)
    (univ.erase (0:ZMod n)) (fun b i => raw i b - t)
    (fun b hb z hz => by linarith only [distance hb hz t]) k
  simpa only [one_mul,mul_one,sq] using a (fun _ => 1)

assert_kernel_only loss

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
