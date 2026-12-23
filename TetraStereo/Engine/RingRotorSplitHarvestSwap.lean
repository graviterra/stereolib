import TetraStereo.Engine.RingRotorSplitHarvestSmooth

/-! # Exact replacement distribution for a fresh independent laboratory row -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
open GaussianBound
open Split.Storage (unpack refresh refresh_meas nearest nearest_meas white_row)
open Split.Storage.Device (resample putRow put_meas earned waiting wait_eq waiting_meas spending
  close_grid mass cube cube_spending)

variable {μ : Measure (Bath (Fin 2))} [IsProbabilityMeasure μ]

theorem patch_independent {J : Type*} (ν : J → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (P : J → Prop) [DecidablePred P] :
    let η := Measure.infinitePi ν
    (η.prod η).map (refresh P) = η := by
  intro η
  apply Measure.eq_infinitePi
  intro s t ht
  have he : (refresh P) ⁻¹' (Set.pi s t) =
      (Set.pi (s.filter P) t) ×ˢ (Set.pi (s.filter (fun i => ¬ P i)) t) := by
    ext w
    simp only [mem_preimage,Set.mem_pi,mem_prod,Finset.mem_coe,Finset.mem_filter,refresh]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [hi.2] using h i hi.1,
        fun i hi => by simpa [hi.2] using h i hi.1⟩
    · rintro ⟨ha,hb⟩ i hi
      split
      · exact ha _ ⟨hi,by assumption⟩
      · exact hb _ ⟨hi,by assumption⟩
  unfold η
  rw [Measure.map_apply (refresh_meas P) (.pi s.countable_toSet fun i _ => ht i),
    he,Measure.prod_prod,Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht i),Finset.prod_filter_mul_prod_filter_not]

theorem Refill.replace (h : Refill μ) (n : ℕ) :
    (μ.prod (μ.map (fun w => unpack w n))).map (putRow n) = μ := by
  have hm : Measurable (fun w : Bath (Fin 2) => unpack w n) := by unfold unpack; fun_prop
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  apply resample _ _ _ _ rfl hm (put_meas n)
  have he : (fun x : Bath (Fin 2) × Bath (Fin 2) => putRow n (x.1,unpack x.2 n)) =
      refresh (fun j : Fin 2 × ℕ => j.2 ≠ n) := by
    funext x j
    rcases j with ⟨i,m⟩
    by_cases h : m = n <;> simp [putRow,refresh,unpack,h]
  rw [he]
  let ν := fun j : Fin 2 × ℕ => μ.map (fun w => w j)
  letI : ∀ j, IsProbabilityMeasure (ν j) := fun j =>
    Measure.isProbabilityMeasure_map (measurable_pi_apply j).aemeasurable
  have he' : μ = Measure.infinitePi ν := by
    have hh := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => measurable_pi_apply j)).mp h.1
    change μ.map id = _ at hh
    rwa [Measure.map_id] at hh
  rw [he']
  exact patch_independent ν _

assert_kernel_only Refill.replace
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
