import TetraStereo.Engine.RingRotorSplitRetroLaw

/-! # Controlling all stopping times through their total -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

variable {ι : Type*} [Fintype ι]
def sumTimes (y : ι → ℝ × ℝ) := ∑ j, ((y j).1+(y j).2)

theorem dist_sumTimes {z : ℕ → ι → ℝ × ℝ} {z' : ι → ℝ × ℝ}
    (hz : ∀ j, ∀ t < (z' j).1, ∀ u < (z' j).2,
      ∀ᶠ i in atTop, t < (z i j).1 ∧ u < (z i j).2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, dist (z i) z' ≤ sumTimes (z i) - sumTimes z' + ε := by
  let d := ε/(4*(Fintype.card ι+1:ℝ))
  have hd : 0 < d := by unfold d; positivity
  have he' : (Fintype.card ι:ℝ)*(4*d) ≤ ε := by
    have hu : (4*(Fintype.card ι+1:ℝ))*d = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  have ha : ∀ᶠ i in atTop, ∀ j, (z' j).1-d < (z i j).1 ∧ (z' j).2-d < (z i j).2 :=
    eventually_all.mpr fun j => hz j _ (sub_lt_self _ hd) _ (sub_lt_self _ hd)
  filter_upwards [ha] with i hi
  let c := fun j => ((z i j).1+(z i j).2)-((z' j).1+(z' j).2)+4*d
  have hc (j : ι) : dist (z i j) (z' j) ≤ c j := by
    obtain ⟨h₁,h₂⟩ := hi j
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
    unfold c
    constructor <;> constructor <;> linarith
  have hp : ∀ j ∈ Finset.univ, 0 ≤ c j := fun j _ => dist_nonneg.trans (hc j)
  have hs : (∑ j, c j) ≤ sumTimes (z i) - sumTimes z' + ε := by
    simp only [sumTimes,c,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    exact add_le_add le_rfl he'
  apply le_trans _ hs
  exact (dist_pi_le_iff (Finset.sum_nonneg hp)).mpr fun j =>
    (hc j).trans (Finset.single_le_sum hp (Finset.mem_univ j))

assert_kernel_only dist_sumTimes

end TetraStereo.Engine.RingSaddle.Depth
