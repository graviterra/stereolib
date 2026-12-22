import TetraStereo.Engine.RingRotorSplitStorageBao

/-! # Bounded reporting errors at finite weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {J : Type*} (j : ℕ → J) (h : ℕ → ℝ)

def average (u : ℕ → ℝ) (n : ℕ) := (∑ k ∈ range n, h k ^ 2 * u k) / energy h n

lemma weighted (hd : ¬ Summable fun n => h n ^ 2) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) : Tendsto (average h u) atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hu (ε/2) (by positivity))
  let D := fun n => ∑ k ∈ range n, h k ^ 2 * (u k - a)
  have hb (n : ℕ) (hn : m ≤ n) : |D n| ≤ |D m| + ε/2 * energy h n := by
    induction n, hn using Nat.le_induction with
    | base => unfold energy; exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      have hx := hm n hn
      rw [Real.dist_eq] at hx
      unfold D
      rw [sum_range_succ,energy,sum_range_succ,mul_add,← add_assoc]
      refine le_trans (abs_add_le _ _) (add_le_add ih ?_)
      rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (ε/2)]
      exact mul_le_mul_of_nonneg_left hx.le (sq_nonneg _)
  have hc := high_energy h hd
  filter_upwards [eventually_ge_atTop m,hc.eventually (eventually_gt_atTop 0),
    hc.eventually (eventually_gt_atTop (|D m|/(ε/2)))] with n hn he hh
  have ht : |D m| < energy h n * (ε/2) := (div_lt_iff₀ (by positivity)).mp hh
  rw [Real.dist_eq, average,div_sub' he.ne',abs_div,abs_of_pos he,
    div_lt_iff₀ he]
  have hD : ∑ k ∈ range n, h k ^ 2 * u k - energy h n * a = D n := by
    simp only [D,energy,mul_sub,sum_sub_distrib,← sum_mul]
  rw [hD]
  linarith only [hb n hn,ht]

def estimated (n : ℕ) (y : ℕ → ℝ) := score id h n y - ∫ z, score j h n z ∂white J

theorem robust (hj : Function.Injective j) (hd : ¬ Summable fun n => h n ^ 2) :
    ∃ D : (ℕ → ℝ) → ℝ, Measurable D ∧ ∀ᵐ w ∂white J, ∀ u y : ℕ → ℝ, ∀ a : ℝ,
      Tendsto u atTop (𝓝 a) → (∀ k, y k = h k * u k + w (j k)) → D y = a := by
  obtain ⟨p,hp,ht⟩ := (centered_tendsto j h hj hd).exists_seq_tendsto_ae
  refine ⟨fun y => limUnder atTop (fun n => estimated j h (p n) y),?_,?_⟩
  · have hm (n) : Measurable (estimated j h n) := by unfold estimated score; fun_prop
    exact (StronglyMeasurable.limUnder (l := atTop) (f := fun n => estimated j h (p n))
      (fun n => (hm _).stronglyMeasurable)).measurable
  filter_upwards [ht] with w hw
  intro u y a hu hy
  apply Tendsto.limUnder_eq
  have hl := ((weighted h hd hu).comp hp.tendsto_atTop).add hw
  rw [add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,average,estimated,centered,score,id_eq,hy,mul_add,
    sum_add_distrib,← add_sub_assoc]
  congr 2
  rw [sum_div]
  apply sum_congr rfl
  intro k _
  ring

assert_kernel_only weighted
assert_kernel_only robust
end TetraStereo.Engine.RingSaddle.Split.Storage
