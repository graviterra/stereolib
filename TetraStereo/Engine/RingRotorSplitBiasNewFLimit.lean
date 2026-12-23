import TetraStereo.Engine.RingRotorSplitBiasNewFRadius

/-! # The minimax accuracy law and vanishing radius for an infinite schedule -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

def firstN (u : ℕ → ℝ) (N : ℕ) := fun i : Fin N => u i
def resolution (s b : ℕ → ℝ) (N : ℕ) := P.radiusN (firstN s N) (firstN b N)
def precisionRisk (s b : ℕ → ℝ) (m : ℝ) (N : ℕ) :=
  P.minimax (firstN s N) (firstN b N) m

variable {s b : ℕ → ℝ}

theorem prefix_energy (N : ℕ) (t : ℝ) :
    P.energy (firstN s N) (firstN b N) t = ∑ i ∈ Finset.range N, cost P.κ (s i) (b i*t) := by
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem prefix_large (hs : ∀ i, 0 ≤ s i)
    (hK : ∀ t : ℝ, t ≠ 0 → ¬Summable fun i => cost P.κ (s i) (b i*t))
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ P.energy (firstN s N) (firstN b N) t := by
  simp_rw [P.prefix_energy]
  exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => cost_nonneg (hs i) _ _)).mp (hK t ht.ne')).eventually (eventually_ge_atTop _)

theorem vanishing (hs : ∀ i, 0 ≤ s i)
    (hK : ∀ t : ℝ, t ≠ 0 → ¬Summable fun i => cost P.κ (s i) (b i*t)) :
    Tendsto (P.resolution s b) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [P.prefix_large hs hK one_pos] with N hN
    exact ha.trans (P.rate_spec (s := firstN s N) (fun i => hs i) hN).1
  intro a ha
  obtain ⟨t,ht,ht'⟩ := exists_between ha
  filter_upwards [P.prefix_large hs hK one_pos,P.prefix_large hs hK ht] with N hN hN'
  have h₀ (i : Fin N) : 0 ≤ firstN s N i := hs i
  obtain ⟨h,h'⟩ := P.rate_spec h₀ hN
  exact lt_of_le_of_lt (P.root_le h₀ h ht h' hN') ht'

variable [IsProbabilityMeasure P.law]

theorem accuracy (hj : P.κ = 1 → P.left ≠ P.right) {m B : ℝ} (hm : 1 ≤ m)
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (hb : ∀ i, |b i| ≤ B)
    (hK : ∀ t : ℝ, t ≠ 0 → ¬Summable fun i => cost P.κ (s i) (b i*t)) :
    Tendsto (P.resolution s b) atTop (𝓝 0) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N in atTop,
      (∀ r : ℝ, (0 < r ∧ (∑ i ∈ Finset.range N, cost P.κ (s i) (b i*r)) = 1) ↔
        r = P.resolution s b N) ∧
      ENNReal.ofReal (c*P.resolution s b N) ≤ P.precisionRisk s b m N ∧
      P.precisionRisk s b m N ≤ ENNReal.ofReal (C*P.resolution s b N) := by
  obtain ⟨c,C,hc,hC,h⟩ := P.finite_minimax hj hm B
  have h₀ (i : ℕ) := (hs i).1
  refine ⟨P.vanishing h₀ hK,c,C,hc,hC,?_⟩
  filter_upwards [P.prefix_large h₀ hK one_pos] with N hN
  have hs' (i : Fin N) : 0 ≤ firstN s N i := h₀ i
  obtain ⟨hp,he⟩ := P.rate_spec hs' hN
  refine ⟨?_,h (s := firstN s N) (b := firstN b N) (fun i => hs i) (fun i => hb i)
    _ hp (P.root_le hs' hp one_pos he hN) he⟩
  intro r
  rw [← P.prefix_energy]
  exact P.rate_unique hs' hN _

assert_kernel_only vanishing
assert_kernel_only accuracy
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
