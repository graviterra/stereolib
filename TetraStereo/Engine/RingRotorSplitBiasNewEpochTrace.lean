import TetraStereo.Engine.RingRotorSplitBiasNewEpochBranch

/-! # A finite binary clock from successive spatial samples -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open BrownianPath
variable {a t : ℝ} {ω : BrownianPath}

variable {N : ℕ}

def epoch (ha : 0 < a) : ℕ → Epoch
  | 0 => initial
  | n+1 => (epoch ha n).step ha

def sampled (ha : 0 < a) (N : ℕ) (ω : BrownianPath) : Word N :=
  fun j => (epoch ha j).bit ha ω

theorem sampled_meas (ha : 0 < a) (N : ℕ) : Measurable (sampled ha N) :=
  measurable_pi_lambda _ fun _ => Epoch.bit_meas _ ha

def codebit (w : Word N) (j : ℕ) := if h : j < N then w ⟨j,h⟩ else false

def agree (ha : 0 < a) (w : Word N) (n : ℕ) : Set BrownianPath :=
  {ω | ∀ j < n, (epoch ha j).bit ha ω = codebit w j}

theorem agree_zero (ha : 0 < a) (w : Word N) : agree ha w 0 = univ := by
  ext; simp [agree]
theorem agree_succ (ha : 0 < a) (w : Word N) (n : ℕ) :
    agree ha w (n+1) = agree ha w n ∩ {ω | (epoch ha n).bit ha ω = codebit w n} := by
  ext ω
  exact Nat.forall_lt_succ_right
theorem agree_known (ha : 0 < a) (w : Word N) (n : ℕ) :
    MeasurableSet (agree ha w n) ∧
      Known observed (epoch ha n).tick (epoch ha n).done (agree ha w n) := by
  induction n with
  | zero => rw [agree_zero]; exact ⟨MeasurableSet.univ,(epoch ha 0).stop.known_univ⟩
  | succ n ih =>
    rw [agree_succ,epoch]
    exact ⟨ih.1.inter ((Epoch.bit_meas _ ha) (measurableSet_singleton _)),
      (ih.2.later (Epoch.step _ ha).stop (Epoch.before _ ha)).inter (Epoch.bit_known _ ha _)⟩

theorem agree_full (ha : 0 < a) (w : Word N) : agree ha w N = sampled ha N ⁻¹' {w} := by
  ext ω
  change (∀ j < N, (epoch ha j).bit ha ω = codebit w j) ↔ sampled ha N ω = w
  constructor
  · intro h
    funext j
    simpa [sampled,codebit,j.isLt] using h j j.isLt
  intro h j hj
  simpa [sampled,codebit,hj] using congrFun h ⟨j,hj⟩

theorem agree_value (ha : 0 < a) (w : Word N) {n : ℕ} (hn : n ≤ N)
    (hw : ω ∈ (epoch ha n).done) (he : ω ∈ agree ha w n) :
    (epoch ha n).value ω = a * height w n := by
  induction n with
  | zero => simp [epoch,initial,Epoch.value,atTime,ω.start,height_zero]
  | succ n ih =>
    rw [agree_succ] at he
    rw [epoch] at hw ⊢
    rw [(epoch ha n).bit_value ha hw,ih (by omega) ((epoch ha n).earlier ha hw).1 he.1,
      show (epoch ha n).bit ha ω = _ from he.2,height_step,jumps,dif_pos (show n < N from hn),codebit,dif_pos (show n < N from hn)]
    unfold signAt
    split <;> ring

assert_kernel_only agree_known
assert_kernel_only agree_value
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
