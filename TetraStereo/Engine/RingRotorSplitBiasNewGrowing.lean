import TetraStereo.Engine.RingRotorSplitBiasNewAtRange

/-! # Every positive reported range through the terminal embedded displacement -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open SplitExit Extrema
variable {N M : ℕ} {α L c : ℝ} {w : Word N} {f : ℝ → ℝ} {τ : ℕ → ℝ}

def cost (α L : ℝ) (M : ℕ) :=
  (4 + log (2*Response.Clock.charge α M))/(2*L)

theorem cost_nonneg (hα : 0 < α) (hL : 0 < L) (hM : 0 < M) :
    0 ≤ cost α L M := by
  have h : (1:ℝ) ≤ M := by exact_mod_cast hM
  unfold cost
  have hh : 1 ≤ Response.Clock.charge α M :=
    one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by linarith))
  have hp := log_nonneg (show 1 ≤ 2*Response.Clock.charge α M by linarith)
  positivity

theorem Embedded.precision (h : Embedded w L M f τ)
    (hα : 0 < α) (hL : 0 < L) (hM : 0 < M) (hn : M ≤ N) (hf : Path f)
    (hc : 0 < c) (ht : hit f c ≤ τ M) :
    |single α hα L c w - high f c| ≤ cost α L M := by
  obtain ⟨k,hk,hspan⟩ := h.span hL hM hf ht
  have hs := hspan.sandwich hα.le (height_zero w) (N := some N) (hk.trans hn)
  rw [← mul_sub,hf.range_eq hc.le,mul_comm L c] at hs
  have hm : log (2*Response.Clock.charge α k) ≤ log (2*Response.Clock.charge α M) := by
    have hp := hspan.one hα.le
    refine log_le_log (by linarith) ?_
    unfold Response.Clock.charge
    gcongr
  rw [energy_identity,cost,div_sub' (by positivity : 2*L ≠ 0),
    abs_div,abs_of_pos (by positivity : 0 < 2*L)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show (2*L)*high f c = 2*(L*high f c) by ring]
  linarith

theorem Embedded.growing (h : Embedded w L M f τ)
    (hα : 0 < α) (hL : 0 < L) (hM : 0 < M) (hn : M ≤ N) (hf : Path f)
    {C : ℝ} (hu : C*L ≤ height w M) :
    ∀ c ∈ Ioc 0 C, |single α hα L c w - high f c| ≤ cost α L M := by
  intro c hc
  refine h.precision hα hL hM hn hf hc.1 ?_
  have ht : 0 ≤ τ M := h.start ▸ h.order (show 0 ∈ Iic M from Nat.zero_le _)
    (show M ∈ Iic M from Nat.le_refl M) (Nat.zero_le _)
  apply (hf.hit_le_iff c _).mpr
  refine ⟨τ M,⟨ht,le_rfl⟩,0,⟨le_rfl,ht⟩,?_⟩
  have hz := h.sample 0 (Nat.zero_le M)
  rw [height_zero,h.start] at hz
  rw [h.sample _ le_rfl] at hu
  apply le_trans _ (le_abs_self _)
  apply le_of_mul_le_mul_left _ hL
  rw [mul_sub,← hz,sub_zero]
  exact (mul_le_mul_of_nonneg_left hc.2 hL.le).trans ((mul_comm L C).le.trans hu)

assert_kernel_only Embedded.precision
assert_kernel_only Embedded.growing
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
