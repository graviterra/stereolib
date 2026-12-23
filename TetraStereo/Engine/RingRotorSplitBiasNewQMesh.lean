import TetraStereo.Engine.RingRotorSplitWidthDecay
import Mathlib.Data.Int.Interval

/-! # Rational dyadic mesh, truncation and refinement -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
namespace Dyadic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℚ → Ω → ℝ}
    {C : ℝ} {s t : ℚ} {n m : ℕ}

def damping := (9:ℝ)/10
theorem damp_pos : 0 < damping := by norm_num [damping]
theorem damp_lt : damping < 1 := by norm_num [damping]

def idx (n : ℕ) (q : ℚ) : ℤ := ⌊(q:ℝ) * 2^n⌋
def point (n : ℕ) (i : ℤ) : ℚ := i / (2:ℚ)^n
def snap (n : ℕ) (q : ℚ) := point n (idx n q)
def cells (m n : ℕ) := Finset.Ico (-((m:ℤ)*2^n)) ((m:ℤ)*2^n)

theorem cardinal (m n : ℕ) : ((cells m n).card:ℝ) = 2*m*2^n := by
  have h := Int.card_Ico_of_le _ _ (show -((m:ℤ)*2^n) ≤ (m:ℤ)*2^n by
    have : (0:ℤ) ≤ m*2^n := by positivity
    exact neg_le_self this)
  have ht : ((cells m n).card:ℤ) = 2*m*2^n := h.trans (by ring)
  exact_mod_cast ht

theorem step (n : ℕ) (i : ℤ) : (point n (i+1) : ℝ) - point n i = 1/(2:ℝ)^n := by
  simp [point]
  ring

theorem truncate (n : ℕ) (q : ℚ) :
    |(q:ℝ)-snap n q| ≤ 1/(2:ℝ)^n := by
  have hp : 0 < (2:ℝ)^n := by positivity
  simp only [snap,point,idx,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Int.floor_le _)))]
  field_simp
  linarith [Int.lt_floor_add_one ((q:ℝ)*2^n)]

theorem member (hq : |(s:ℝ)| < m) (n : ℕ) : idx n s ∈ cells m n := by
  rw [cells,Finset.mem_Ico,idx,Int.le_floor,Int.floor_lt]
  push_cast
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hq
  rw [← neg_mul]
  exact ⟨mul_le_mul_of_nonneg_right h₁.le (by positivity),
    mul_lt_mul_of_pos_right h₂ (by positivity)⟩

theorem refine_step (n : ℕ) (q : ℚ) :
    snap (n+1) q = snap n q ∨
    snap (n+1) q = point (n+1) (2*idx n q+1) ∧
      2*idx n q = idx (n+1) q - 1 := by
  have h₁ : 2*idx n q ≤ idx (n+1) q := by
    rw [idx,idx,Int.le_floor,pow_succ]
    push_cast
    linarith [Int.floor_le ((q:ℝ)*2^n)]
  have h₂ : idx (n+1) q < 2*idx n q+2 := by
    rw [idx,idx,Int.floor_lt,pow_succ]
    push_cast
    linarith [Int.lt_floor_add_one ((q:ℝ)*2^n)]
  by_cases h : idx (n+1) q = 2*idx n q
  · left
    simp only [snap,h,point,Int.cast_mul,Int.cast_ofNat,pow_succ]
    field_simp
  right
  rw [snap,show idx (n+1) q = 2*idx n q+1 by omega]
  simp

assert_kernel_only truncate
assert_kernel_only refine_step
end Dyadic
end TetraStereo.Engine.RingSaddle.Wiener
