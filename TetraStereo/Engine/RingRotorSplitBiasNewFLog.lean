import TetraStereo.Engine.RingRotorSplitBiasNewFLimit

/-! # Uniform logarithmic growth at the harmonic endpoint -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

private theorem log_increment {n : ℕ} (hn : 1 ≤ n) :
    Real.log (↑(n+1:ℕ)) - Real.log n ≤ (n:ℝ)⁻¹ ∧
    (n:ℝ)⁻¹ ≤ 2*(Real.log (↑(n+1:ℕ)) - Real.log n) := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := one_pos.trans_le h₁
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · rw [← Real.log_div (by positivity) hp.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    exact le_of_eq (by field_simp; ring)
  have hl := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
  rw [Real.log_div hp.ne' (by positivity)] at hl
  have hx : (n:ℝ)⁻¹ ≤ 2*(1-n/(n+1:ℝ)) := by
    field_simp
    linarith
  linarith

private theorem log_partial {a : ℕ → ℝ} (ha : Size a 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      c * Real.log N ≤ ∑ i ∈ Finset.range N, a i ∧
      ∑ i ∈ Finset.range N, a i ≤ C * Real.log N := by
  obtain ⟨c,C,hc,hC,h⟩ := ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  let S := fun n => ∑ i ∈ Finset.range n, a i
  let d := c*Real.log N-S N
  let D := S N-2*C*Real.log N
  have h₀ (n : ℕ) (hn : N ≤ n) :
      c*Real.log n-d ≤ S n ∧ S n ≤ 2*C*Real.log n+D := by
    induction n,hn using Nat.le_induction with
    | base => unfold d D; constructor <;> linarith
    | succ n hn ih =>
      obtain ⟨⟨hl,hu⟩,hp⟩ := hN n hn
      rw [Real.rpow_neg (Nat.cast_nonneg n),Real.rpow_one] at hl hu
      have hm : S (n+1) = S n + a n := Finset.sum_range_succ a n
      obtain ⟨h₁,h₂⟩ := log_increment hp
      rw [hm]
      constructor
      · linarith [mul_le_mul_of_nonneg_left h₁ hc.le]
      · linarith [mul_le_mul_of_nonneg_left h₂ hC.le]
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c/2,3*C,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,hlog.eventually (eventually_ge_atTop (2*d/c)),
    hlog.eventually (eventually_ge_atTop (D/C))] with n hn hd hD
  obtain ⟨h₁,h₂⟩ := h₀ n hn
  change c/2 * Real.log n ≤ S n ∧ S n ≤ 3*C * Real.log n
  constructor <;> linarith [(div_le_iff₀ hc).mp hd,(div_le_iff₀ hC).mp hD]

theorem power_log {b : ℕ → ℝ} (hb : Size (fun n => |b n|) (1/P.κ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      c * Real.log N ≤ ∑ i ∈ Finset.range N, |b i|^P.κ ∧
      ∑ i ∈ Finset.range N, |b i|^P.κ ≤ C * Real.log N := by
  apply log_partial
  have h := hb.power P.small.le
  rwa [div_mul_cancel₀ _ P.small.ne'] at h

assert_kernel_only power_log
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
