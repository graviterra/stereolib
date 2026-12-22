import TetraStereo.Engine.RingRotorSplitBiasNewAddNoise

/-! # Ideal panels resolve the entire curve as their levels fill the positive axis -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open Launch Launch.FiniteShift
variable [IsProbabilityMeasure μ] {ε : ℝ} {P : Process μ ℱ B}
  {I : Type} [Fintype I] {q : I → Ioi (0:ℝ)} {σ : ℝ}

theorem noise_tail (he : 0 < ε) : ∃ M : ℝ, normal.real {z | M ≤ |z|} ≤ ε := by
  let S (n : ℕ) := {z : ℝ | n ≤ |z|}
  have hm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const measurable_id.abs
  have ha : Antitone S := by
    intro n k h z h'
    exact le_trans (show (n:ℝ) ≤ k by exact_mod_cast h) (show (k:ℝ) ≤ |z| from h')
  have hz : (⋂ n, S n) = ∅ := by
    ext z
    simp only [mem_iInter,notMem_empty,iff_false]
    obtain ⟨n,hn⟩ := exists_nat_gt |z|
    exact fun h => hn.not_ge (h n)
  have ht := tendsto_measure_iInter_atTop (μ := normal)
    (fun n => (hm n).nullMeasurableSet) ha ⟨0,measure_ne_top normal _⟩
  rw [hz,measure_empty] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
  exact ⟨(n:ℝ),(ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le).trans_eq
    (ENNReal.toReal_ofReal he.le)⟩

variable {J : ℕ → Type} [∀ n, Fintype (J n)] {Q : (n : ℕ) → J n → Ioi (0:ℝ)}
  {r : ℕ → ℝ}

def covers (Q : (n : ℕ) → J n → Ioi (0:ℝ)) :=
  ∀ c : Ioi (0:ℝ), ∀ u : ℝ, 0 < u → ∀ᶠ n in atTop, ∃ i, |(Q n i:ℝ)-c| < u

theorem panel_reads (P : Process μ ℱ B) (hq : covers Q) (hr : Tendsto r atTop (𝓝 0)) :
    reads (fun n => panelLaw P (Q n) (r n)) := by
  intro c u e hu he
  obtain ⟨M,hM⟩ := noise_tail he
  have ht : Tendsto (fun n => |r n| * M) atTop (𝓝 0) := by
    simpa using hr.abs.mul_const M
  filter_upwards [hq c _ (half_pos hu),ht.eventually (gt_mem_nhds (half_pos hu))] with n hn ht'
  obtain ⟨i,hi⟩ := hn
  exact ⟨fun y => y i,measurable_pi_apply i,fun d _ =>
    (panel_error P (Q n) (r n) d c i (M := M) (by linarith)).trans hM⟩

theorem panel_reverse (P : Process μ ℱ B) (hq : covers Q) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => deficiency (fun d => (panelLaw P (Q n) (r n) d).map Prod.snd)
      P.curveLaw) atTop (𝓝 0) :=
  joint.reverse (P := P) (W := fun n => panelLaw P (Q n) (r n))
    (fun _ d _ => panel_fst _ _ _ d) (panel_reads P hq hr)

assert_kernel_only panel_reads
assert_kernel_only panel_reverse
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
