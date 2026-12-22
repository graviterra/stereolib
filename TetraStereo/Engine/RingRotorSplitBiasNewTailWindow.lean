import TetraStereo.Engine.RingRotorSplitBiasNewTail

/-! # Future finite-dimensional law restricted to a past event -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a : ℝ} {E : Set Ω}

theorem Process.tail_insert (P : Process μ ℱ B) (ha : 0 ≤ a)
    (hE : MeasurableSet[ℱ a] E) (k : ℝ) {S : Finset ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hS : ∀ u ∈ S, u ∈ Icc 0 s) :
    (μ.restrict E).map (sampleTimes (tailDrift B k a) (insert s S) t) =
      (((μ.restrict E).map (sampleTimes (tailDrift B k a) S s)).prod
        ((gaussianReal 0 (t-s).toNNReal).withDensity (density k (t-s)))).map (extendSlice s) := by
  let F := sampleTimes (tailDrift B k a) S s
  have hF : Measurable[ℱ (a+s)] F := sampleTimes_meas hs hS (P.tail_adapted k ha)
  have hu : a+s ≤ a+t := by linarith
  have hi := (P.meas ((add_nonneg ha hs).trans hu)).sub (P.meas (add_nonneg ha hs))
  have hj : Measurable (fun ω => (F ω,k*(t-s)+(B (a+t) ω-B (a+s) ω))) :=
    (hF.mono (ℱ.le _) le_rfl).prodMk (measurable_const.add hi)
  have hp := P.tail_product (add_nonneg ha hs) hu hF
    (ℱ.mono (le_add_of_nonneg_right hs) E hE) k
  rw [show a+t-(a+s) = t-s by ring] at hp
  have h : (fun ω => tailDrift B k a t ω - tailDrift B k a s ω) =
      (fun ω => k*(t-s)+(B (a+t) ω-B (a+s) ω)) := by
    funext ω
    unfold tailDrift
    ring
  rw [sampleTimes_insert,show (fun ω => (sampleTimes (tailDrift B k a) S s ω,
       tailDrift B k a t ω - tailDrift B k a s ω)) =
      (fun ω => (F ω,k*(t-s)+(B (a+t) ω-B (a+s) ω))) by
        funext ω; exact Prod.ext rfl (congrFun h ω),
      ← Measure.map_map (extendSlice_meas s) hj,hp]

theorem Process.tail_finite (P : Process μ ℱ B) (ha : 0 ≤ a) (hE : MeasurableSet[ℱ a] E)
    (k : ℝ) (S : Finset ℝ) (ht : 0 ≤ t) (hS : ∀ u ∈ S, u ∈ Icc 0 t) :
    (μ.restrict E).map (sampleTimes (tailDrift B k a) S t) =
      μ E • μ.map (sampleTimes (drift B k) S t) := by
  have step (t s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (S : Finset ℝ)
      (h : ∀ u ∈ S, u ∈ Icc 0 s)
      (ih : (μ.restrict E).map (sampleTimes (tailDrift B k a) S s) =
        μ E • μ.map (sampleTimes (drift B k) S s)) :
      (μ.restrict E).map (sampleTimes (tailDrift B k a) (insert s S) t) =
        μ E • μ.map (sampleTimes (drift B k) (insert s S) t) := by
    rw [P.tail_insert ha hE k hs hst h,P.drift_map hs hst h k,ih,
      Measure.prod_smul_left,Measure.map_smul]
  induction S using Finset.induction_on_max generalizing t with
  | h0 =>
    have hz : (μ.restrict E).map (sampleTimes (tailDrift B k a) ∅ 0) =
        μ E • μ.map (sampleTimes (drift B k) ∅ 0) := by
      have hz (Y : ℝ → Ω → ℝ) (hy : ∀ ω, Y 0 ω = 0) :
          sampleTimes Y ∅ 0 = fun _ => (0,0) := by
        funext ω
        simp [sampleTimes,hy,Pi.zero_def]
      rw [hz _ (by simp [tailDrift]),hz _ (by simp [drift,P.start])]
      simp [Measure.map_const]
    have h := step t 0 le_rfl ht ∅ (by simp) hz
    have h0 (Y : ℝ → Ω → ℝ) (hy : ∀ ω, Y 0 ω = 0) :
        sampleTimes Y (insert 0 ∅) t = sampleTimes Y ∅ t := by
      funext ω
      refine Prod.ext ?_ rfl
      funext u
      by_cases hu : u = 0 <;> simp [sampleTimes,hu,hy]
    rw [h0 _ (by simp [tailDrift]),h0 _ (by simp [drift,P.start])] at h
    exact h
  | step s S h ih =>
    simp only [Finset.forall_mem_insert] at hS
    have h' : ∀ u ∈ S, u ∈ Icc 0 s := fun u hu => ⟨(hS.2 u hu).1,(h u hu).le⟩
    exact step t s hS.1.1 hS.1.2 S h' (ih hS.1.1 h')

assert_kernel_only Process.tail_finite
end TetraStereo.Engine.RingSaddle.Wiener
