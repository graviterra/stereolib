import TetraStereo.Combinatorics.FourLawUBits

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

def penalty (D : Data n) (k : ℕ) (L : List (ZMod n)) (b : Word n) (i : ZMod n) :=
  let pos := moment D k (0::i::L)
  if b i then moment D k (0::L) - pos else pos

def entry (D : Data n) (k : ℕ) (S : Finset (ZMod n)) (b : Word n) (L : List (ZMod n)) :=
  2 * moment D k (0::L) - ∑ i ∈ S, penalty D k L b i

def measured (D : Data n) (k : ℕ) (S : Finset (ZMod n)) (b : Word n) : Table (Index n) :=
  fun i j => entry D k S b (letters i ++ letters j)

variable [Fact p.Prime] {v : Word p}

theorem penalty_eq (hp : Odd p) (L : List (ZMod p)) (le : L.length ≤ 4) (b : Word p)
    (i : ZMod p) : (penalty (parityCounts 6 v) (ones v).card L b i : ℝ) =
    (freq univ (place v) v : ℝ) *
      ∑ z ∈ blocks v, if b i ≠ z i then mono L z else 0 := by
  unfold penalty
  dsimp only
  rw [apply_ite Rat.cast, Rat.cast_sub,conditioned hp L (by omega),
    conditioned hp (i::L) (by simp;omega)]
  cases bi : b i
  · rw [if_neg (by decide)]
    congr 1
    exact sum_congr rfl fun z _ => by cases t : z i <;> simp [mono,raw,t]
  rw [if_pos rfl,← mul_sub,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun z _ => by cases t : z i <;> simp [mono,raw,t]

theorem matrix_read (hp : Odd p) (S : Finset (ZMod p)) (b : Word p) :
    Models v S b (measured (parityCounts 6 v) (ones v).card S b) (freq univ (place v) v) := by
  intro i j
  let L := letters i ++ letters j
  have le : L.length ≤ 4 := by
    unfold L;rw [List.length_append];have := short i;have := short j;omega
  rw [measured,entry,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sum,
    conditioned hp L (by omega)]
  simp_rw [penalty_eq hp (letters i ++ letters j) le]
  rw [← mul_sum,mul_left_comm (2:ℝ),← mul_sub,mul_sum,sum_comm (s := S),← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp only [diff,L,mono,List.map_append,List.prod_append]
  ring

assert_kernel_only matrix_read

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
