import TetraStereo.Engine.RingRotorSplitStorageClear

/-! # Nearby overlap and distant singularity at a fine mesh -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)
variable (H : CompactSteps S) {s : ℝ}
open Filter

omit [Fintype ι] in
lemma exists_positive (hδ : Power.Size (fun n => D.mesh (n-1)) s) :
    ∃ n, 0 < D.radius n := by
  obtain ⟨a,_,ha,_,hδ⟩ := hδ
  obtain ⟨n,hn,hp⟩ := (hδ.and (eventually_gt_atTop 0)).exists
  have hh : 0 < D.mesh (n-1) := lt_of_lt_of_le (by positivity) hn.1
  unfold mesh at hh
  exact ⟨n-1,by linarith⟩

def neighboring (S : Schedule ι) (r : ℝ) :=
  ∀ u v : Phase ι, mid S 0 u ≠ mid S 0 v →
    ‖mid S 0 v - mid S 0 u‖ < r →
    ¬ D.law S u ≪ D.law S v ∧ ¬ D.law S v ≪ D.law S u ∧ ¬ D.law S u ⟂ₘ D.law S v

def separated (S : Schedule ι) (R : ℝ) :=
  ∀ u v : Phase ι, R < ‖mid S 0 v - mid S 0 u‖ → D.law S u ⟂ₘ D.law S v

include H

theorem near_far (hi : Invertible S)
    (h : ¬ Summable (fun n => scale S (n+1)^2))
    (hs : Summable (D.weight S)) (hw : ∃ n, 0 < D.radius n) :
    (∃ r : ℝ, 0 < r ∧ D.neighboring S r) ∧
      D.separated S (H.hi * ∑' j, D.weight S j) := by
  obtain ⟨n,hn⟩ := hw
  obtain ⟨r,hr,hb⟩ := D.inner H hn
  refine ⟨⟨r,hr,?_⟩,?_⟩
  · intro u v he hg
    have hc := D.comparison H h hs u v
    exact ⟨mt hc.1.mp he,mt hc.2.mp he,D.overlap H hi u v (hb _ hg)⟩
  · intro u v hx
    exact D.separation H h hs u v (fun hm => not_lt_of_ge (D.outer H hs hm) hx)

assert_kernel_only near_far

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
