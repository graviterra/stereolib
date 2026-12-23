import TetraStereo.Engine.RingRotorSplitBiasNewPAffine

/-! # A single continuous Gaussian component rules out all one-sided interior zeros -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Vary
open Spectral
open Inverse (Pair infoAt info_pos)
open Launch (Bath stream)
variable (S : ℕ → Pair) (i : ℕ)

open Launch (normal)
local instance pathTouchMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance pathTouchBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def contact (K : Set ℝ) (b : ℝ) : Set C(ℝ,ℝ) :=
  {f | (∃ t ∈ K, f t = 0) ∧ (∀ t ∈ K, 0 ≤ b * f t)}

theorem contact_closed {K : Set ℝ} (hK : IsCompact K) (b : ℝ) : IsClosed (contact K b) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F := {p : C(ℝ,ℝ) × K | p.1 p.2 = 0}
  have hF : IsClosed F := isClosed_eq (by fun_prop) continuous_const
  have he : {f : C(ℝ,ℝ) | ∃ t ∈ K, f t = 0} = Prod.fst '' F := by
    ext f
    constructor
    · rintro ⟨x,hx,hz⟩
      exact ⟨(f,⟨x,hx⟩),hz,rfl⟩
    · rintro ⟨⟨f,t⟩,ht,rfl⟩
      exact ⟨t,t.2,ht⟩
  have hc : IsClosed {f : C(ℝ,ℝ) | ∃ t ∈ K, f t = 0} := by rw [he]; exact isClosedMap_fst_of_compactSpace _ hF
  apply IsClosed.inter hc
  change IsClosed {f : C(ℝ,ℝ) | ∀ t ∈ K, 0 ≤ b * f t}
  simp only [setOf_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const
    (continuous_const.mul (continuous_eval_const _))

theorem null_contact {K : Set ℝ} (hK : IsCompact K) {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ ω ∂stream, fullPath S i ω ∉ contact K b := by
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  have hM : MeasurableSet {ω | fullPath S i ω ∉ contact K b} :=
    ((fullPath_meas S i) (contact_closed hK b).measurableSet).compl
  obtain ⟨A,hA,he⟩ := shared_shift S i
  have ha := Measure.ae_ae_of_ae_prod (fit_law.quasiMeasurePreserving.ae hA)
  rw [← fit_law.map_eq, ae_map_iff fit_law.measurable.aemeasurable hM]
  refine (Measure.ae_prod_iff_ae_ae (hM.preimage fit_law.measurable)).mpr ?_
  filter_upwards [ha] with p hp
  let D := {x | fit p x ∈ A ∧ fullPath S i (fit p x) ∈ contact K b}
  have hd : D.Subsingleton := by
    rintro x ⟨hx,⟨u,hu,hux⟩,hg⟩ y ⟨hy,⟨v,hv,hvy⟩,hf⟩
    have h₁ : 0 ≤ b*(x-y) := by
      apply nonneg_of_mul_nonneg_left _ (influence_pos S i v)
      linear_combination hg v hv + b * he p x y hx hy v + b * hvy
    have h₂ : 0 ≤ b*(y-x) := by
      apply nonneg_of_mul_nonneg_left _ (influence_pos S i u)
      linear_combination hf u hu + b * he p y x hy hx u + b * hux
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show b*(x-y) = 0 from by linarith)).resolve_left hb
  filter_upwards [hp,ae_iff.mpr (show normal {x | ¬x ∉ D} = 0 by
    simpa using hd.measure_zero normal)] with x hx hy
  exact fun hz => hy ⟨hx,hz⟩

assert_kernel_only contact_closed
assert_kernel_only null_contact
end TetraStereo.Engine.RingSaddle.Vary
