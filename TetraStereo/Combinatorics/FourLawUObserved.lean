import TetraStereo.Combinatorics.FourLawUProgram

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

abbrev Vector (n : ℕ) := Index n → ℝ

def bilinear (D : Data n) (k : ℕ) (L : List (ZMod n)) (v w : Vector n) :=
  ∑ i, ∑ j, v i * w j *
    (moment D k (0 :: (L ++ letters i ++ letters j)) : ℝ)

variable [Fact p.Prime] {x₀ : Word p}

theorem evaluated (hp : Odd p) (x : Word p) (L : List (ZMod p)) (h : L.length ≤ 1)
    (v w : Vector p) :
    bilinear (parityCounts 6 x) (ones x).card L v w =
      (freq univ (place x) x : ℝ) *
        ∑ z ∈ blocks x, mono L z * (eval v z * eval w z) := by
  have e (i j : Index p) :=
    conditioned (v := x) hp (L ++ letters i ++ letters j)
      (by simp only [List.length_append];have := short i;have := short j;omega)
  unfold bilinear
  simp_rw [e]
  simp only [mul_sum]
  have split (z : Word p) : eval v z * eval w z =
      ∑ i, (v i * mono (letters i) z) * eval w z := by
    change (∑ i, v i * mono (letters i) z) * eval w z = _
    rw [sum_mul]
  simp only [split,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [eval,mono,List.map_append,List.prod_append,mul_sum]
  exact sum_congr rfl fun j _ => by ring

def normalize (x : Word n) (v : Vector n) : Scalar n :=
  fun z => Real.sqrt (freq univ (place x) x : ℝ) * eval v z

theorem normalized_cost (x : Word n) (v : Vector n) : Order raw 2 (normalize x v) :=
  (Order.const _).mul (eval_cost _)

theorem normalized (hp : Odd p) (x : Word p) (L : List (ZMod p)) (h : L.length ≤ 1)
    (v w : Vector p) :
    bilinear (parityCounts 6 x) (ones x).card L v w =
      ∑ z ∈ blocks x, mono L z * (normalize x v z * normalize x w z) := by
  rw [evaluated hp x L h,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [normalize,normalize,mul_mul_mul_comm (Real.sqrt _) (eval v z),
    Real.mul_self_sqrt (multiplicity x).le]
  ring

assert_kernel_only normalized

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
