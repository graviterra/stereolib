import TetraStereo.Combinatorics.UniversalOrbitHingeFourPlane

/-!
# Mirror paths in every neighbourhood of the regular tetrahedron

A parabola in the plane of the two length differences connects opposite
parameters while missing the origin. The construction can preserve a
nonzero signed volume exactly, even when all six distances have an
arbitrarily small prescribed positive tolerance.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}

open Set Filter
open scoped Topology unitInterval

abbrev Config := XYZ (Fin 4) → ℝ

def turn (r : ℝ) (t : I) : ℝ × ℝ :=
  (r*(1-2*t.val),r*t.val*(1-t.val))

theorem turn_nonzero {r : ℝ} (hr : 0 < r) (t : I) : turn r t ≠ (0,0) := by
  intro e
  obtain ⟨f,g⟩ := Prod.mk.inj e
  have h := (mul_eq_zero.mp f).resolve_left hr.ne'
  have i : t.val = 1/2 := by linarith only [h]
  rw [i] at g
  linarith only [hr,g]

theorem turn_small {δ : ℝ} (hδ : 0 < δ) (t : I) :
    turn (δ/2) t ∈ Metric.ball (0,0) δ := by
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,turn,abs_lt]
  have low := t.property.1
  have high := t.property.2
  have h := mul_nonneg low (sub_nonneg.mpr high)
  have j : t.val*(1-t.val) ≤ 1 := by linarith only [high,sq_nonneg t.val]
  constructor
  · constructor <;> nlinarith only [low,high,hδ]
  constructor <;> nlinarith only [hδ,h,j]

theorem local_bypass (S : Set Config) (h : ∀ᶠ u in 𝓝 (0,0), chart u ∈ S) :
    ∃ r : ℝ, 0 < r ∧ Mirror.bypass mark S (chart (r,0)) := by
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp h
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  have hc : Continuous (turn r) := by unfold turn; fun_prop
  have source : chart (turn r 0) = chart (r,0) := by simp [turn]
  have target : chart (turn r 1) = chart (-r,-(0:ℝ)) := by norm_num [turn]
  refine ⟨r,hr,_,endpoint r 0,⟨⟨_,continuous_chart.comp hc⟩,source,target⟩,fun t => ?_⟩
  exact ⟨sub (turn_small hδ t),chiral_iff.mpr (turn_nonzero hr t)⟩

theorem every_neighbourhood (S : Set Config) (h : S ∈ 𝓝 (chart (0,0))) :
    ∃ r : ℝ, 0 < r ∧ Mirror.bypass mark S (chart (r,0)) :=
  local_bypass S (continuous_chart.continuousAt.preimage_mem_nhds h)

def tight (ε : ℝ) : Set Config :=
  {ρ | volumeAt 1 (decode ρ) 0 2 3 = height ∧
    ∀ i j, i ≠ j → |‖decode ρ i-decode ρ j‖-1| < ε}

theorem small_edges {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Mirror.bypass mark (tight ε) (chart (r,0)) := by
  apply local_bypass
  apply Filter.Eventually.and
  · exact Eventually.of_forall fun u => volume u.1 u.2
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases e : i = j
  · exact Eventually.of_forall fun _ n => (n e).elim
  have atSite (k : Fin 4) : Continuous (fun u => decode (chart u) k) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    exact continuous_pi fun l => (continuous_apply (k,l)).comp continuous_chart
  have c := (((atSite i).sub (atSite j)).norm.sub (continuous_const (y := (1:ℝ)))).abs
  have one : ‖decode (chart (0,0)) i - decode (chart (0,0)) j‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using regular i j e)
  have g : |‖decode (chart (0,0)) i - decode (chart (0,0)) j‖ - 1| < ε := by
    simpa only [one,sub_self,abs_zero] using hε
  exact (c.continuousAt.eventually (gt_mem_nhds g)).mono fun _ hu _ => hu

assert_kernel_only turn_nonzero
assert_kernel_only turn_small
assert_kernel_only local_bypass
assert_kernel_only every_neighbourhood
assert_kernel_only small_edges
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
