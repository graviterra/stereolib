import TetraStereo.Engine.RingRotorSplitWidthNodes

/-! # The physical information sum can miss the last partial sum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open Split Split.Storage

variable {x : ℕ → ℝ} {v K α : ℝ} {n : ℕ} {f : C(Interval,ℝ)}

/-- The exact-trajectory information summand at physical index i in 0,…,N-1. -/
def information (α : ℝ) (n : ℕ) (x : ℕ → ℝ) (i : Fin (n+1)) :=
  (exp (x i)+α)^2 * exp (2*walkSum x i)

def allowance (K α : ℝ) := max (log ((exp K+α)^2)) (4*K)

theorem last_node (h : Nodes x n v f) (hv : 0 < v) (hk : ∀ j, |x j| ≤ K) :
    ∃ i : Fin (n+1), level v n * peak f ≤ walkSum x i + K := by
  obtain ⟨j,hj,ht⟩ := h.hit hv
  rcases hj.eq_or_lt with rfl|hj'
  · exact ⟨⟨n,Nat.lt_succ_self _⟩,by
      rw [walkSum_succ] at ht
      exact ht.trans (add_le_add le_rfl (le_of_abs_le (hk _)))⟩
  · exact ⟨⟨j,hj'⟩,ht.trans (le_add_of_nonneg_right ((abs_nonneg _).trans (hk 0)))⟩

theorem information_panel (h : Nodes x n v f) (hv : 0 < v)
    (hk : ∀ j, |x j| ≤ K) (ha : 0 ≤ α) {B : ℝ} (hb : allowance K α ≤ B) :
    Panel n (information α n x) (2*level v n) B (peak f) := by
  unfold allowance at hb
  constructor
  · intro i
    refine ⟨by unfold information; positivity,?_⟩
    have hd : 0 < (exp K+α)^2 := by positivity
    have hw := exp_le_exp.mpr (le_of_abs_le (hk i))
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ exp (x i)+α)
      (add_le_add hw (le_refl α)) 2
    refine (mul_le_mul_of_nonneg_right he (exp_pos (2*walkSum x i)).le).trans ?_
    rw [← exp_log hd,← exp_add,exp_le_exp]
    have hp := h.upper hv i i.isLt.le
    linarith [(le_max_left _ _).trans hb]
  · obtain ⟨i,hi⟩ := last_node h hv hk
    refine ⟨i,?_⟩
    have he : exp (-K) ≤ exp (x i)+α :=
      (exp_le_exp.mpr (abs_le.mp (hk i)).1).trans (le_add_of_nonneg_right ha)
    unfold information
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos _).le he 2) (exp_pos _).le)
    rw [sq,← exp_add,← exp_add,exp_le_exp]
    linarith [(le_max_right _ _).trans hb]

assert_kernel_only information_panel

end TetraStereo.Engine.RingSaddle.Width
