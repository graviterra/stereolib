import TetraStereo.KernelOnly
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Extended mapping theorem for varying experiments

No common coupling or measurable factorization of the output through the
input is required. The finite observations may be restricted to sets of
full probability. The input topology only needs countable neighborhood
bases and the closed-set approximation property for Portmanteau. No
particular metric is chosen, including on compact-open function spaces.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
namespace TetraStereo.Engine.RingSaddle.Response

variable {Ω Ω' E F : Type*} [TopologicalSpace E] {x : ℕ → Ω → E}
    {A_n : ℕ → Set Ω} {A : Set Ω'}

private def traces (x : ℕ → Ω → E) (A_n : ℕ → Set Ω) (m : ℕ) :=
  closure {u | ∃ n ≥ m, ∃ w ∈ A_n n, x n w = u}

private theorem traces_anti (x : ℕ → Ω → E) (A_n : ℕ → Set Ω) :
    Antitone (traces x A_n) := by
  intro i j hij
  apply closure_mono
  rintro _ ⟨n,hn,w,hw,hx⟩
  exact ⟨n,hij.trans hn,w,hw,hx⟩

variable [FirstCountableTopology E]

private theorem traces_limit {u : E} (hu : u ∈ ⋂ m, traces x A_n m) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∃ w : ℕ → Ω,
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 u) ∧ ∀ i, w i ∈ A_n (n i) := by
  obtain ⟨U,hU⟩ := (𝓝 u).exists_antitone_basis
  have he (m : ℕ) : ∃ n ≥ m, ∃ w ∈ A_n n, x n w ∈ U m := by
    obtain ⟨y,hy,n,hn,w,hw,rfl⟩ :=
      mem_closure_iff_nhds.mp (mem_iInter.mp hu m) (U m) (hU.mem m)
    exact ⟨n,hn,w,hw,hy⟩
  choose n hn w hw hx using he
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  exact ⟨n,ht,w,hU.tendsto hx,hw⟩

variable [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {x' : Ω' → E}

/-- A varying event comparison using outer probabilities. The events need
not be measurable, even in the completed probability spaces. -/
theorem event_bound_ennreal (hm : ∀ n, AEMeasurable (x n) μ) (hm' : AEMeasurable x' ν)
    (hx : Tendsto (β := ProbabilityMeasure E)
      (fun n => ⟨μ.map (x n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map x', Measure.isProbabilityMeasure_map hm'⟩))
    (h : ∀ᵐ ω' ∂ν, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω')) →
      (∀ i, w i ∈ A_n (n i)) → ω' ∈ A) :
    limsup (fun n => μ (A_n n)) atTop ≤ ν A := by
  let D := traces x A_n
  have hd (m : ℕ) : IsClosed (D m) := isClosed_closure
  have hi : IsClosed (⋂ m, D m) := isClosed_iInter hd
  have hu : ν.map x' (⋂ m, D m) ≤ ν A := by
    rw [Measure.map_apply_of_aemeasurable hm' hi.measurableSet]
    apply measure_mono_ae
    filter_upwards [h] with ω' hw
    intro hy
    obtain ⟨n,hn,w,hw',he⟩ := traces_limit (x := x) (A_n := A_n) (u := x' ω') hy
    exact hw n hn w hw' he
  refine le_trans ?_ hu
  haveI : IsProbabilityMeasure (ν.map x') := Measure.isProbabilityMeasure_map hm'
  rw [(traces_anti x A_n).measure_iInter
    (fun i => (hd i).measurableSet.nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  apply le_iInf
  intro m
  have he : ∀ᶠ n in atTop, μ (A_n n) ≤ μ.map (x n) (D m) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [Measure.map_apply_of_aemeasurable (hm n) (hd m).measurableSet]
    apply measure_mono
    intro ω hy
    exact subset_closure ⟨n,hn,ω,hy,rfl⟩
  exact (limsup_le_limsup he).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hx (hd m))

theorem event_bound (hm : ∀ n, AEMeasurable (x n) μ) (hm' : AEMeasurable x' ν)
    (hx : Tendsto (β := ProbabilityMeasure E)
      (fun n => ⟨μ.map (x n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map x', Measure.isProbabilityMeasure_map hm'⟩))
    (h : ∀ᵐ ω' ∂ν, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω')) →
      (∀ i, w i ∈ A_n (n i)) → ω' ∈ A) :
    limsup (fun n => μ.real (A_n n)) atTop ≤ ν.real A := by
  have hb : ∀ᶠ n in atTop, μ (A_n n) ≤ 1 :=
    Eventually.of_forall fun _ => prob_le_one
  simp only [measureReal_def]
  rw [ENNReal.limsup_toReal_eq ENNReal.one_ne_top hb]
  exact ENNReal.toReal_mono (measure_ne_top ν A) (event_bound_ennreal hm hm' hx h)

theorem event_bound_same {x' : Ω → E} {A : Set Ω}
    (hx : TendstoInDistribution x atTop x' μ)
    (h : ∀ᵐ ω' ∂μ, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω')) →
      (∀ i, w i ∈ A_n (n i)) → ω' ∈ A) :
    limsup (fun n => μ.real (A_n n)) atTop ≤ μ.real A :=
  event_bound hx.forall_aemeasurable hx.aemeasurable_limit hx.tendsto h

variable [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {z : ℕ → Ω → F} {z' : Ω' → F} {G : ℕ → Set Ω}

/-- Extended mapping with different source spaces and full-probability
domains. The law hypothesis is weak convergence of the input pushforwards. -/
theorem mapping_laws_on (hm : ∀ n, AEMeasurable (x n) μ) (hm' : AEMeasurable x' ν)
    (hx : Tendsto (β := ProbabilityMeasure E)
      (fun n => ⟨μ.map (x n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map x', Measure.isProbabilityMeasure_map hm'⟩))
    (hz : ∀ n, AEMeasurable (z n) μ) (hz' : AEMeasurable z' ν)
    (hg : ∀ n, ∀ᵐ w ∂μ, w ∈ G n)
    (h : ∀ᵐ ω' ∂ν, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      (∀ i, w i ∈ G (n i)) →
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω')) →
      Tendsto (fun i => z (n i) (w i)) atTop (𝓝 (z' ω'))) :
    Tendsto (β := ProbabilityMeasure F)
      (fun n => ⟨μ.map (z n), Measure.isProbabilityMeasure_map (hz n)⟩) atTop
      (𝓝 ⟨ν.map z', Measure.isProbabilityMeasure_map hz'⟩) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro S hs
  have hu : limsup (fun n => μ (G n ∩ z n ⁻¹' S)) atTop ≤ ν (z' ⁻¹' S) := by
    apply event_bound_ennreal hm hm' hx
    filter_upwards [h] with ω' hw
    intro n hn w ht hh
    exact hs.mem_of_tendsto (hw n hn w (fun i => (hh i).1) ht)
      (Eventually.of_forall fun i => (hh i).2)
  simp only [ProbabilityMeasure.coe_mk]
  rw [Measure.map_apply_of_aemeasurable hz' hs.measurableSet]
  apply le_trans _ hu
  refine limsup_le_limsup ?_
  filter_upwards with n
  rw [Measure.map_apply_of_aemeasurable (hz n) hs.measurableSet]
  apply measure_mono_ae
  filter_upwards [hg n] with ω hw
  exact fun hy => ⟨hw,hy⟩

theorem mapping_laws (hm : ∀ n, AEMeasurable (x n) μ) (hm' : AEMeasurable x' ν)
    (hx : Tendsto (β := ProbabilityMeasure E)
      (fun n => ⟨μ.map (x n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map x', Measure.isProbabilityMeasure_map hm'⟩))
    (hz : ∀ n, AEMeasurable (z n) μ) (hz' : AEMeasurable z' ν)
    (h : ∀ᵐ ω' ∂ν, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω')) →
      Tendsto (fun i => z (n i) (w i)) atTop (𝓝 (z' ω'))) :
    Tendsto (β := ProbabilityMeasure F)
      (fun n => ⟨μ.map (z n), Measure.isProbabilityMeasure_map (hz n)⟩) atTop
      (𝓝 ⟨ν.map z', Measure.isProbabilityMeasure_map hz'⟩) := by
  refine mapping_laws_on (G := fun _ => univ) hm hm' hx hz hz'
    (fun _ => Eventually.of_forall fun _ => mem_univ _) ?_
  filter_upwards [h] with ω hw
  exact fun n hn w _ => hw n hn w

theorem mapping_on {x' : Ω → E} {z' : Ω → F}
    (hx : TendstoInDistribution x atTop x' μ)
    (hz : ∀ n, AEMeasurable (z n) μ) (hz' : AEMeasurable z' μ)
    (hg : ∀ n, ∀ᵐ w ∂μ, w ∈ G n)
    (h : ∀ᵐ ω' ∂μ, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      (∀ i, w i ∈ G (n i)) →
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω')) →
      Tendsto (fun i => z (n i) (w i)) atTop (𝓝 (z' ω'))) :
    TendstoInDistribution z atTop z' μ :=
  ⟨hz,hz',mapping_laws_on hx.forall_aemeasurable hx.aemeasurable_limit hx.tendsto hz hz' hg h⟩

theorem mapping {x' : Ω → E} {z' : Ω → F}
    (hx : TendstoInDistribution x atTop x' μ)
    (hz : ∀ n, AEMeasurable (z n) μ) (hz' : AEMeasurable z' μ)
    (h : ∀ᵐ ω' ∂μ, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ w : ℕ → Ω,
      Tendsto (fun i => x (n i) (w i)) atTop (𝓝 (x' ω')) →
      Tendsto (fun i => z (n i) (w i)) atTop (𝓝 (z' ω'))) :
    TendstoInDistribution z atTop z' μ :=
  ⟨hz,hz',mapping_laws hx.forall_aemeasurable hx.aemeasurable_limit hx.tendsto hz hz' h⟩

assert_kernel_only event_bound_ennreal
assert_kernel_only event_bound
assert_kernel_only event_bound_same
assert_kernel_only mapping_laws_on
assert_kernel_only mapping_laws
assert_kernel_only mapping_on
assert_kernel_only mapping
end TetraStereo.Engine.RingSaddle.Response
