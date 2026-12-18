import TetraStereo.Combinatorics.FourLawVNear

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

/-- Pair counts at registered additive offsets. -/
def pairs (x : ZMod n → Bool) (d : ZMod n) := ∑ a, raw a x * raw (a+d) x

structure Swap (x y : ZMod n → Bool) (i j : ZMod n) : Prop where
  ne : i ≠ j
  xi : x i = true
  yj : y j = true
  delta : ∀ a, raw a x - raw a y = (if a=i then 1 else 0) - (if a=j then 1 else 0)

theorem swapped (h : (ones x \ ones y).card = 1) (k : (ones y \ ones x).card = 1) :
    ∃ i j, Swap x y i j := by
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  obtain ⟨j,hj⟩ := card_eq_one.mp k
  have e (a) : x a = true ∧ y a ≠ true ↔ a = i := by
    simpa [ones] using (show a ∈ ones x \ ones y ↔ a ∈ ({i} : Finset _) by rw [hi])
  have f (a) : y a = true ∧ x a ≠ true ↔ a = j := by
    simpa [ones] using (show a ∈ ones y \ ones x ↔ a ∈ ({j} : Finset _) by rw [hj])
  have ai := (e i).mpr rfl
  have aj := (f j).mpr rfl
  refine ⟨i,j,⟨by rintro rfl;exact ai.2 aj.1,ai.1,aj.1,?_⟩⟩
  intro a
  simp only [← e a,← f a]
  cases ex : x a <;> cases ey : y a <;> simp [raw,ex,ey]

def gap (x y : ZMod n → Bool) (i j d : ZMod n) :=
  raw (i+d) x - raw (j-d) y

variable {i j : ZMod n}

/-- One exchange converts a quadratic correlation discrepancy into
the first difference of the reflected label discrepancy. -/
theorem derivative (h : Swap x y i j) (d : ZMod n) :
    pairs x d - pairs y d = gap x y i j d - gap x y i j (d+(j-i)) := by
  have a (t) : raw t x * raw (t+d) x - raw t y * raw (t+d) y =
      (raw t x - raw t y) * raw (t+d) x + raw t y * (raw (t+d) x - raw (t+d) y) := by ring
  rw [pairs,pairs,← sum_sub_distrib]
  simp_rw [a,h.delta]
  simp only [sub_mul,mul_sub,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero,
    sum_add_distrib,sum_sub_distrib,← eq_sub_iff_add_eq,sum_ite_eq',mem_univ,if_true]
  rw [gap,gap,show i+(d+(j-i))=j+d by abel,show j-(d+(j-i))=i-d by abel]
  ring

assert_kernel_only derivative

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
