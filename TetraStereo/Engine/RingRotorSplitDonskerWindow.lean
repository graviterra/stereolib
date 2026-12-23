import TetraStereo.Engine.RingRotorSplitDonskerLaw
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # A path is determined by its finite windows under compact convergence -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

def window (T : ℝ) (f : C(ℝ,ℝ)) : C(Interval,ℝ) :=
  ⟨fun t => f (T*t.val), by fun_prop⟩

lemma continuous_window (T : ℝ) : Continuous (window T) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(ℝ,ℝ) × Interval => p.1 (T*p.2.val))
  fun_prop

def FlatStart (f : C(ℝ,ℝ)) : Prop := ∀ t : ℝ, f t = f (max t 0)

def shadow (A : Set C(ℝ,ℝ)) (T : ℝ) :=
  closure (window T '' {f | f ∈ A ∧ FlatStart f})

theorem shadow_limit {A : Set C(ℝ,ℝ)} (hA : IsClosed A)
    {x : ℕ → C(ℝ,ℝ)} {z : C(ℝ,ℝ)} {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hx : Tendsto x atTop (𝓝 z)) (hs : ∀ i, FlatStart (x i))
    (h : ∀ i, window (T i) (x i) ∈ shadow A (T i)) : z ∈ A := by
  let δ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hp (i) : 0 < δ i := by unfold δ; positivity
  have he (i) : ∃ f ∈ A, FlatStart f ∧
      dist (window (T i) f) (window (T i) (x i)) < δ i := by
    obtain ⟨_,⟨f,⟨ha,hf⟩,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (h i) _ (hp i)
    exact ⟨f,ha,hf,by rwa [dist_comm]⟩
  choose f ha hf hd using he
  refine hA.mem_of_tendsto (show Tendsto f atTop (𝓝 z) from ?_) (Eventually.of_forall ha)
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  obtain ⟨b,hb⟩ := hK.bddAbove
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hx K hK
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hT.eventually (eventually_gt_atTop 0),hT.eventually (eventually_ge_atTop b),
    hδ.eventually (gt_mem_nhds (half_pos hε)),hu _ (half_pos hε)] with i hi hi' hd' hu'
  intro t ht
  have hr : max t 0 ≤ T i := max_le ((hb ht).trans hi') hi.le
  let u : Interval := ⟨max t 0/T i,div_nonneg (le_max_right _ _) hi.le,
    (div_le_one hi).mpr hr⟩
  have hr' : T i * u.val = max t 0 := mul_div_cancel₀ _ hi.ne'
  have hv := (ContinuousMap.dist_lt_iff (hp i)).mp (hd i) u
  change dist (f i (T i*u.val)) (x i (T i*u.val)) < δ i at hv
  rw [hr', ← hf i t, ← hs i t] at hv
  have hw := hu' t ht
  rw [dist_comm] at hv
  exact (dist_triangle _ (x i t) _).trans_lt ((add_lt_add hw (hv.trans hd')).trans_eq
    (add_halves _))

assert_kernel_only shadow_limit
end TetraStereo.Engine.RingSaddle.Width
