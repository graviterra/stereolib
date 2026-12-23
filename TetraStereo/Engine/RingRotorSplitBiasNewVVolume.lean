import TetraStereo.Engine.RingRotorSplitBiasNewFEndpoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # A volume comparison for arbitrary finite packs of translates -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Pointwise

theorem pack_comparison [FiniteDimensional ℝ E]
    (I : Finset E) {S : Set E} (ho : IsOpen S) (hS : (0:E) ∈ S)
    {m : ℝ} (hm : ∀ z ∈ S, ‖z‖ < m) (x : E) {t : ℝ} (ht : 0 < t)
    (hd : ∀ i ∈ I, ∀ j ∈ I, ∀ z : E, z-i ∈ S → z-j ∈ S → i = j)
    (hc : ∀ i ∈ I, ∀ z : E, z-i ∈ S → t⁻¹ • (z-x) ∈ S) :
    (I.card:ℝ) ≤ t^Module.finrank ℝ E := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let μ : Measure E := Measure.addHaar
  haveI : Measure.IsAddHaarMeasure μ := by unfold μ; infer_instance
  let A (i : E) (U : Set E) := (fun z => z-i) ⁻¹' U
  have ha (i U) : μ (A i U) = μ U := by
    simp only [A,sub_eq_add_neg,measure_preimage_add_right]
  have hn : 0 < μ S := ho.measure_pos μ ⟨0,hS⟩
  have hf : μ S ≠ ∞ := ne_of_lt ((measure_mono
    (show S ⊆ Metric.closedBall (0:E) m from fun z hz => by
      rw [Metric.mem_closedBall,dist_zero_right]; exact (hm _ hz).le)).trans_lt
    (isCompact_closedBall _ _).measure_lt_top)
  have hA : (I : Set E).PairwiseDisjoint (fun i => A i S) := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun {_} hz hz' => hij (hd i hi j hj _ hz hz')
  have hu : (⋃ i ∈ I, A i S) ⊆ A x (t • S) := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    exact ⟨_,hc i hi z hz,smul_inv_smul₀ ht.ne' _⟩
  have hs : μ (A x (t • S)) ≠ ∞ := by
    rw [ha,μ.addHaar_smul_of_nonneg ht.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have h := measureReal_mono hu hs
  rw [measureReal_biUnion_finset hA (fun i _ => (measurable_id.sub measurable_const)
    ho.measurableSet) (fun i _ => by rw [ha]; exact hf)] at h
  simp only [measureReal_def,ha,μ.addHaar_smul_of_nonneg ht.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _),Finset.sum_const,nsmul_eq_mul] at h
  exact le_of_mul_le_mul_right h (ENNReal.toReal_pos hn.ne' hf)

assert_kernel_only pack_comparison
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
