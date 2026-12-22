import TetraStereo.Engine.RingRotorSplitBiasNewIdealForward

/-! # Explicit quarter-power mesh, square-root panel size and reciprocal square-root noise -/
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

abbrev Number (t : ℝ) := Fin ⌊t^2⌋₊

def levels (t : ℝ) (ht : 0 < t) (i : Number t) : Ioi (0:ℝ) :=
  ⟨((i.val:ℝ)+1)/t,by exact div_pos (by positivity) ht⟩

theorem mesh_close {t : ℝ} (ht : 0 < t) (c : Ioi (0:ℝ)) (hc : (c:ℝ)+1 < t) :
    ∃ i, |(levels t ht i:ℝ)-c| ≤ 1/t := by
  have hc' : (0:ℝ) < c := c.property
  have ht' : 1 ≤ t := by linarith
  have hlo := Nat.floor_le (mul_nonneg hc'.le ht.le)
  have hhi := Nat.lt_floor_add_one ((c:ℝ)*t)
  have hsz : ⌊(c:ℝ)*t⌋₊+1 ≤ ⌊t^2⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_one]
    nlinarith
  refine ⟨⟨⌊(c:ℝ)*t⌋₊,hsz⟩,?_⟩
  change |(↑⌊(c:ℝ)*t⌋₊+1)/t - (c:ℝ)| ≤ 1/t
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ ht).mpr hhi.le))]
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',← sub_div,div_le_iff₀ ht]
  linarith

theorem mesh_covers (T : ℕ → ℝ) (ht : ∀ n, 0 < T n)
    (h : Tendsto T atTop atTop) : covers (fun n => levels (T n) (ht n)) := by
  intro c u hu
  have hv : Tendsto (fun n => 1 / T n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  filter_upwards [h.eventually (eventually_gt_atTop ((c:ℝ)+1)),
    hv.eventually (gt_mem_nhds hu)] with n hn h'
  obtain ⟨i,hi⟩ := mesh_close (ht n) c hn
  exact ⟨i,hi.trans_lt h'⟩

theorem ideal_mesh (P : Process μ ℱ B) (T : ℕ → ℝ) (ht : ∀ n, 0 < T n)
    (h : Tendsto T atTop atTop) :
    let G := fun n d =>
      (panelLaw P (levels (T n) (ht n)) (1/(T n)^2) d).map Prod.snd
    (∀ n, deficiency P.curveLaw (G n) = 0) ∧
      Tendsto (fun n => deficiency (G n) P.curveLaw) atTop (𝓝 0) := by
  intro G
  refine ⟨fun n => panel_forward _ _ _,panel_reverse P (mesh_covers T ht h) ?_⟩
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by norm_num)).comp h)

assert_kernel_only mesh_covers
assert_kernel_only ideal_mesh
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
