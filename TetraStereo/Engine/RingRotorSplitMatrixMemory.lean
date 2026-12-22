import TetraStereo.Engine.RingRotorSplitMatrixStake

/-! # The signed linear lag as a predictable process with bounded quadratic variation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : ℕ → Ω → ℝ} {l : ℝ}

variable {ρ d : ℝ} {h : ℕ → ℝ}

def signPath (d : ℝ) (R : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => d
  | n+1, x => R n x * signPath d R n x

def signedTurn (d : ℝ) (R : ℕ → Ω → ℝ) (h : ℕ → ℝ) (x : Ω) (n : ℕ) :=
  h n * signPath d R n x

def memory (ρ : ℝ) (R : ℕ → Ω → ℝ) (h : ℕ → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n+1, x => R n x * (h n + ρ*memory ρ R h n x)

def innovation (ρ l : ℝ) (R : ℕ → Ω → ℝ) (h : ℕ → ℝ) (n : ℕ) (x : Ω) :=
  (h n * (h n + ρ*memory ρ R h n x)) * (R n x-l)

namespace Signs
variable (H : Signs μ R l) (G : Guide ρ h)
include H

omit [IsProbabilityMeasure μ] in
lemma signed (hd : |d| = 1) (n : ℕ) (x : Ω) : |signPath d R n x| = 1 := by
  induction n with
  | zero => exact hd
  | succ n ih => rw [signPath,abs_mul,H.sign,ih,one_mul]

omit [IsProbabilityMeasure μ] in
lemma memory_eq (ρ : ℝ) (h : ℕ → ℝ) (hd : |d| = 1) (n : ℕ) (x : Ω) :
    memory ρ R h n x = signPath d R n x * linear ρ (signedTurn d R h x) n := by
  induction n with
  | zero => simp [memory,linear]
  | succ n ih =>
    have he : signPath d R n x^2 = 1 := by rw [← sq_abs,H.signed hd,one_pow]
    rw [memory,ih,linear,signPath,signedTurn]
    linear_combination -R n x * h n * he

omit [IsProbabilityMeasure μ] in
lemma adapted_memory (ρ : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    Measurable[H.past n] (memory ρ R h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (H.current n).mul (measurable_const.add
      (measurable_const.mul (ih.mono (H.past.mono (Nat.le_succ n)) le_rfl)))

include G

omit [IsProbabilityMeasure μ] in
lemma before_bound (n : ℕ) (x : Ω) :
    |memory ρ R h n x| ≤ G.g n ∧ |h n + ρ*memory ρ R h n x| ≤ G.g (n+1) := by
  have step (j : ℕ) (hj : |memory ρ R h j x| ≤ G.g j) :
      |h j + ρ*memory ρ R h j x| ≤ G.g (j+1) := by
    refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (G.absorb j))
    rw [abs_mul,abs_of_pos G.hρ]
    exact mul_le_mul (le_add_of_nonneg_right G.hc.le) hj (abs_nonneg _) (by linarith [G.hρ,G.hc])
  suffices h : |memory ρ R h n x| ≤ G.g n from ⟨h,step n h⟩
  induction n with
  | zero => simpa only [memory,abs_zero] using (G.pos 0).le
  | succ n ih =>
    rw [memory,abs_mul,H.sign,one_mul]
    exact step n ih

theorem innovations :
    ∀ᵐ x ∂μ, ∃ c, Tendsto (fun n => ∑ j ∈ range n, innovation ρ l R h j x) atTop (𝓝 c) := by
  let A : Stake H :=
    { w := fun n x => h n * (h n + ρ*memory ρ R h n x)
      pred := fun n => measurable_const.mul
        (measurable_const.add (measurable_const.mul (H.adapted_memory ρ h n)))
      b := fun n => 2*G.g (n+1)^2
      bound := by
        intro n x
        have ht := (G.turn n).trans
          (mul_le_of_le_one_left (G.pos (n+1)).le G.hc'.le)
        have hr : |R n x-l| ≤ 2 := (abs_sub _ _).trans (by linarith [H.sign n x,H.mean_bound])
        rw [abs_mul,abs_mul]
        refine (mul_le_mul (mul_le_mul ht (H.before_bound G n x).2 (abs_nonneg _)
          (G.pos _).le) hr (abs_nonneg _) (mul_self_nonneg _)).trans_eq ?_
        ring
      finite := by
        have hs := ((summable_nat_add_iff 1).mpr G.summ).mul_left 4
        refine hs.congr fun n => ?_
        ring }
  exact A.convergence

assert_kernel_only innovations
assert_kernel_only memory_eq
end Signs
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
