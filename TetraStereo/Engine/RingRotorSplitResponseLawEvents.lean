import TetraStereo.Engine.RingRotorSplitResponseLawVector
import TetraStereo.Engine.RingRotorSplitResponseTopology

/-!
# Joint weak convergence via closed observation events

Finite vectors of positive-level readings are continuous for the specified
convergence. The bound for closed events need only hold for events which
are measurable on both sides.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {c d : ℝ} [IsProbabilityMeasure μ]
open Response Response.Clock
variable {ι : Type*} {X : ℕ → Ω → ℕ → ℝ} {L : ℕ → ℝ} {N : ℕ → Option ℕ} {a : ℝ}

def obsVector (C : ι → ℝ) (Y : Observation ι) (i : ι) : ℝ × ℝ × ℝ :=
  (Y.curve (C i),Y.derivative (C i),Y.ratio i)

theorem vector_tendsto {C : ι → ℝ} (hc : ∀ i, 0 < C i)
    {Y : ℕ → Observation ι} {Z : Observation ι} (h : Converges C Y Z) :
    Tendsto (fun n => obsVector C (Y n)) atTop (𝓝 (obsVector C Z)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hl := (h.1 _ _ (hc i) le_rfl).1.tendsto_at (left_mem_Icc.mpr le_rfl)
  exact hl.prodMk_nhds ((h.2 i).1.prodMk_nhds (h.2 i).2)

theorem vector_closed {C : ι → ℝ} (hc : ∀ i, 0 < C i)
    {F : Set (ι → ℝ × ℝ × ℝ)} (hF : IsClosed F) :
    ClosedEvent C (obsVector C ⁻¹' F) :=
  fun _ _ h hu => hF.mem_of_tendsto (vector_tendsto hc h) (Eventually.of_forall hu)

private theorem weak_of_closed {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] {G : ℕ → Ω → E} {g : Ω → E}
    (hg : ∀ n, Measurable (G n)) (ht : Measurable g)
    (hl : ∀ F, IsClosed F → limsup (fun n => μ.real (G n ⁻¹' F)) atTop ≤ μ.real (g ⁻¹' F)) :
    TendstoInDistribution G atTop g μ := by
  refine ⟨fun n => (hg n).aemeasurable,ht.aemeasurable,?_⟩
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro F hF
  simp only [ProbabilityMeasure.coe_mk,measureReal_def,Measure.map_apply (hg _) hF.measurableSet,
    Measure.map_apply ht hF.measurableSet]
  exact hl F hF

omit m in
private theorem obs_set {F : Set (ι → ℝ × ℝ × ℝ)}
    {C K : ι → ℝ} {a l : ℝ} {n : Option ℕ} {x : Ω → ℕ → ℝ} :
    {ω | observation C K a l n (x ω) ∈ obsVector C ⁻¹' F} =
      (fun ω => responseVector C K a l n (x ω)) ⁻¹' F := by
  have he (ω) : obsVector C (observation C K a l n (x ω)) = responseVector C K a l n (x ω) :=
    funext (fun _ => rfl)
  simp only [preimage,mem_setOf_eq,he]

omit m in
private theorem lim_set {F : Set (ι → ℝ × ℝ × ℝ)} {C K : ι → ℝ} :
    {ω | limitObs C K (track B ω) ∈ obsVector C ⁻¹' F} =
      (fun ω => limitVector C K (track B ω)) ⁻¹' F := by
  have he (ω) : obsVector C (limitObs C K (track B ω)) = limitVector C K (track B ω) :=
    funext (fun _ => rfl)
  simp only [preimage,mem_setOf_eq,he]

theorem Process.vector_of_measurable_closed [Fintype ι] (H : Process μ ℱ B)
    (ha : 0 ≤ a) (hp : ∀ n, Covers 1 (N n)) (hm : ∀ n i, Measurable (fun ω => X n ω i))
    (C K : ι → ℝ) (hc : ∀ i, 0 < C i)
    (hl : ∀ A, ClosedEvent C A →
      (∀ n, MeasurableSet {ω | observation C K a (L n) (N n) (X n ω) ∈ A}) →
      MeasurableSet {ω | limitObs C K (track B ω) ∈ A} →
      limsup (fun n => μ.real {ω | observation C K a (L n) (N n) (X n ω) ∈ A}) atTop ≤
        μ.real {ω | limitObs C K (track B ω) ∈ A}) :
    TendstoInDistribution (fun n ω => responseVector C K a (L n) (N n) (X n ω))
      atTop (fun ω => limitVector C K (track B ω)) μ := by
  have hg n := responseVector_meas C K (L n) ha (hp n) (hm n)
  have ht := H.limitVector_meas C K
  apply weak_of_closed hg ht
  intro F hF
  have hz := hl _ (vector_closed hc hF)
  simp only [obs_set,lim_set] at hz
  exact hz (fun n => hg n hF.measurableSet) (ht hF.measurableSet)

theorem Process.vector_of_closed [Fintype ι] (H : Process μ ℱ B)
    (ha : 0 ≤ a) (hp : ∀ n, Covers 1 (N n)) (hm : ∀ n i, Measurable (fun ω => X n ω i))
    (C K : ι → ℝ) (hc : ∀ i, 0 < C i)
    (hl : ∀ A, ClosedEvent C A →
      limsup (fun n => μ.real {ω | observation C K a (L n) (N n) (X n ω) ∈ A}) atTop ≤
        μ.real {ω | limitObs C K (track B ω) ∈ A}) :
    TendstoInDistribution (fun n ω => responseVector C K a (L n) (N n) (X n ω))
      atTop (fun ω => limitVector C K (track B ω)) μ :=
  H.vector_of_measurable_closed ha hp hm C K hc (fun A h _ _ => hl A h)

assert_kernel_only vector_closed
assert_kernel_only Process.vector_of_measurable_closed
assert_kernel_only Process.vector_of_closed
end TetraStereo.Engine.RingSaddle.Wiener
