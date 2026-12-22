import TetraStereo.Engine.RingRotorSplitRetroDistribution

/-! # From future independence to the scalar martingale bets -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

/-- Exactly the information revealed after n readings. -/
def pastRatios (hm : ∀ i, Measurable (X i)) : Filtration ℕ m where
  seq n := ⨆ j ∈ Iio n, MeasurableSpace.comap (X j) inferInstance
  mono' _ _ h := biSup_mono (Iio_subset_Iio h)
  le' _ := iSup₂_le fun j _ => (hm j).comap_le

def futureRatios (X : ℕ → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Ici n, MeasurableSpace.comap (X j) inferInstance

theorem future_fresh (hi : ∀ n, Indep (ℱ n) (futureRatios X n) μ)
    (n : ℕ) (Y : Ω → ℝ) (hy : Measurable[ℱ n] Y) : IndepFun Y (X n) μ := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left
    (indep_of_indep_of_le_right (hi n) (le_iSup₂ (f := fun j (_ : j ∈ Ici n) =>
      MeasurableSpace.comap (X j) inferInstance) n (mem_Ici.mpr le_rfl))) hy.comap_le

theorem past_adapted (hm : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable[pastRatios hm (n+1)] (X n) := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂ (f := fun j (_ : j ∈ Iio (n+1)) => MeasurableSpace.comap (X j) inferInstance)
    n (mem_Iio.mpr (Nat.lt_succ_self _))

theorem past_future (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (n : ℕ) :
    Indep (pastRatios hm n) (futureRatios X n) μ :=
  indep_iSup_of_disjoint (fun j => (hm j).comap_le) hi.iIndep (Iio_disjoint_Ici le_rfl)

variable [IsProbabilityMeasure μ]

/-- With no auxiliary information, independence of the log ratios gives all
the freshness assumptions needed for the discrete stopping theorems. -/
theorem iid_natural (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hk : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : 0 < variance (X 0) μ) :
    Online μ (pastRatios hm) X K (variance (X 0) μ) :=
  online_iid (past_adapted hm) hi (future_fresh (past_future hm hi)) hid hk hz hv

assert_kernel_only future_fresh
assert_kernel_only iid_natural

end TetraStereo.Engine.RingSaddle.Depth
