import TetraStereo.Engine.RingRotorSplitBiasNewFControl

/-! # A uniform Borel estimator attaining the finite kick rate -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

variable [IsProbabilityMeasure P.law]

theorem risk_upper (hj : P.κ = 1 → P.left ≠ P.right) {m : ℝ} (hm : 0 ≤ m) (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} [Fintype ι] {s b : ι → ℝ},
      (∀ i, s i ∈ Icc (0:ℝ) 1) → (∀ i, |b i| ≤ B) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → P.energy s b ρ = 1 →
      ∃ g : (ι → ℝ) → ℝ, Measurable g ∧
        ∀ t : ℝ, |t| ≤ m → P.absRisk s b t g ≤ ENNReal.ofReal (K*ρ) := by
  obtain ⟨c,C,hc,hC,h⟩ := P.hellinger_bounded hj (B*(2*(m+1)))
  have hz : 0 ≤ ∑' j, P.charge C (c/256) j := tsum_nonneg fun j => by unfold charge; positivity
  refine ⟨(∑' j, P.charge C (c/256) j)+1,by positivity,?_⟩
  intro ι _ s b hs hb ρ hρ hρ' he
  have h₀ (n) := (hs n).1
  obtain ⟨j,hj,_⟩ := grid_cover hρ (by simpa using hm : |(0:ℝ)| ≤ m)
  obtain ⟨g,hg,hg'⟩ := P.score_selector s b ρ ⟨j,hj⟩
  refine ⟨g,hg,?_⟩
  intro t ht
  obtain ⟨i,hi,hi'⟩ := grid_cover hρ ht
  have hd {v : ℝ} (hv : |v| ≤ m+1) := P.deficit_sandwich hs hb h (grid_size hρ hρ' hi) hv
  apply P.nearby_risk (fun x => hg' x i hi) hi' hρ (by positivity : 0 < c/256)
  · apply (hd (show |t| ≤ m+1 by linarith)).2.trans
    apply mul_le_of_le_one_right hC.le
    rw [← he]
    exact P.energy_mono h₀ b (by rw [abs_of_pos hρ]; exact hi')
  intro k hk
  have hk' := (hd (grid_size hρ hρ' hk)).1
  have hx := (mul_le_mul_of_nonneg_left (P.grid_energy h₀ he i k) hc.le).trans hk'
  linarith

def minimax (s b : ι → ℝ) (m : ℝ) :=
  ⨅ g : (ι → ℝ) → ℝ, ⨅ (_ : Measurable g), ⨆ t : ℝ, ⨆ (_ : |t| ≤ m), P.absRisk s b t g

theorem finite_minimax (hj : P.κ = 1 → P.left ≠ P.right) {m : ℝ} (hm : 1 ≤ m) (B : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {ι : Type} [Fintype ι] {s b : ι → ℝ},
      (∀ i, s i ∈ Icc (0:ℝ) 1) → (∀ i, |b i| ≤ B) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → P.energy s b ρ = 1 →
      ENNReal.ofReal (c*ρ) ≤ P.minimax s b m ∧
        P.minimax s b m ≤ ENNReal.ofReal (C*ρ) := by
  obtain ⟨c,hc,h⟩ := P.risk_lower
  obtain ⟨C,hC,H⟩ := P.risk_upper hj (zero_le_one.trans hm) B
  refine ⟨c,C,hc,hC,?_⟩
  intro ι _ s b hs hb ρ hp hρ he
  constructor
  · apply le_iInf
    intro g
    apply le_iInf
    intro hg
    obtain ⟨t,ht,hl⟩ := h (fun n => (hs n).1) b m ρ hp (hρ.trans hm) he g hg
    exact le_iSup_of_le t (le_iSup_of_le ht hl)
  obtain ⟨g,hg,hl⟩ := H hs hb ρ hp hρ he
  exact iInf_le_of_le g (iInf_le_of_le hg (iSup_le fun t => iSup_le (hl t)))

assert_kernel_only risk_upper
assert_kernel_only finite_minimax
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
