import TetraStereo.Engine.RingRotorSplitDonskerCell
import TetraStereo.Engine.RingRotorSplitBiasNewWNodes

/-! # The same increments define the full polygon and a coarse Brownian approximation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

def fine (X : ℕ → Ω → ℝ) (v : ℝ) (n : ℕ) (ω : Ω) :=
  polygon n (ordinate X v n ω)

def coarse (X : ℕ → Ω → ℝ) (v : ℝ) (m n : ℕ) (ω : Ω) :=
  polygon m (fun j => ordinate X v n ω (j*(n/m)))

lemma convex_bound {x y c a ε : ℝ} (hx : |x-c| ≤ ε) (hy : |y-c| ≤ ε)
    (h : a ∈ Icc (0:ℝ) 1) : |(1-a)*x+a*y-c| ≤ ε := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  have hl := sub_nonneg.mpr h.2
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ hl, mul_le_mul_of_nonneg_left h₃ h.1]
  linarith only [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_left h₄ h.1]

omit [MeasurableSpace Ω] in
theorem approximation {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hl : m+2 ≤ n/m)
    (hv : 0 < v) {ε : ℝ} (he : 0 < ε) {ω : Ω} (hg : ω ∉ bad X m n v ε) :
    dist (fine X v n ω) (coarse X v m n ω) ≤ 2*ε := by
  refine (ContinuousMap.dist_le (by positivity)).mpr ?_
  intro t
  obtain ⟨j,hj,ha⟩ := polygon_index hm t
  obtain ⟨k,hk,hb⟩ := polygon_index hn t
  obtain ⟨hl',hu'⟩ := cell_inside hm hl t ha hb
  let c := ordinate X v n ω (j*(n/m)-1)
  have h {r : ℕ} (hr : j*(n/m)-1 ≤ r) (hr' : r ≤ j*(n/m)-1+2*(n/m)) :
      |ordinate X v n ω r - c| ≤ ε := safe_ordinate hn hv hg hj hr hr'
  have hf : dist (fine X v n ω t) c ≤ ε := by
    rw [Real.dist_eq,fine,polygon_eval hn _ t hk hb]
    exact convex_bound (h hl' (by omega)) (h (by omega) hu')
      ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hc : dist (coarse X v m n ω t) c ≤ ε := by
    rw [Real.dist_eq,coarse,polygon_eval hm _ t hj ha,add_one_mul]
    exact convex_bound (h (by omega) (by omega)) (h (by omega) (by omega))
      ⟨by linarith [ha.1],by linarith [ha.2]⟩
  rw [two_mul]
  exact (dist_triangle_right _ _ c).trans (add_le_add hf hc)

assert_kernel_only approximation
end TetraStereo.Engine.RingSaddle.Width
