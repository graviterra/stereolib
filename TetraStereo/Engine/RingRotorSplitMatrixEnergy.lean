import Mathlib.Data.Nat.Dist
import TetraStereo.Engine.RingRotorSplitMatrixLag

/-! # Exact double-sum expression and linear lag identity for the turn energy -/
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {ρ q : ℝ} {δ : ℕ → ℝ}

/-- Both indices begin at zero. Index zero denotes the turn from R₁ to R₂. -/
def energy (ρ : ℝ) (δ : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, ρ^(Nat.dist i j) * δ i * δ j

lemma linear_sum (ρ : ℝ) (δ : ℕ → ℝ) (n : ℕ) :
    ρ * linear ρ δ n = ∑ j ∈ range n, ρ^(Nat.dist n j) * δ j := by
  induction n with
  | zero => simp [linear]
  | succ n ih =>
    rw [linear,mul_add,ih,mul_sum,sum_range_succ,add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (by simp [Nat.dist])
    have : Nat.dist (n+1) i = Nat.dist n i + 1 := by
      have := mem_range.mp hi
      unfold Nat.dist
      omega
    rw [this,pow_succ']
    ring

lemma energy_step (ρ : ℝ) (δ : ℕ → ℝ) (n : ℕ) :
    energy ρ δ (n+1) = energy ρ δ n + δ n^2 + 2*δ n*(ρ*linear ρ δ n) := by
  have hl : ∑ i ∈ range n, ρ^(Nat.dist i n) * δ i * δ n = δ n*(ρ*linear ρ δ n) := by
    rw [linear_sum,mul_sum]
    exact sum_congr rfl fun i _ => by rw [Nat.dist_comm]; ring
  have hr : ∑ i ∈ range n, ρ^(Nat.dist n i) * δ n * δ i = δ n*(ρ*linear ρ δ n) := by
    rw [linear_sum,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [energy,sum_range_succ,sum_add_distrib,hl,hr,Nat.dist_self,pow_zero,one_mul]
  ring

theorem energy_identity (ρ : ℝ) (δ : ℕ → ℝ) (n : ℕ) :
    energy ρ δ n = (∑ j ∈ range n, (1-ρ^2)*linear ρ δ j^2) + linear ρ δ n^2 := by
  induction n with
  | zero => simp [energy,linear]
  | succ n ih =>
    rw [energy_step,ih,sum_range_succ,linear]
    ring

assert_kernel_only energy_identity
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
