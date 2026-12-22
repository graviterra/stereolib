import TetraStereo.Engine.RingRotorSplitStorageCompact

/-! # Concrete finite-width comparisons in Appendix A -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} [Fintype ι] {S : Schedule ι}

namespace Device
variable (D : Device ι) (H : CompactSteps S)

def law (S : Schedule ι) (u : Phase ι) := D.sensor.law (draws ι) S u

def mesh (n : ℕ) := 2*D.radius n

def budget (H : CompactSteps S) (h : ¬ Summable (fun n => scale S (n+1) ^ 2))
    (hs : Summable (fun n => D.mesh n / |scale S (n+1)|)) : Budget S where
  regular := H.regular
  drift := fun n => (H.step n).ne'
  decay := fun i n => (H.bound_damp i n).1
  width := D.radius
  nonneg := D.nonneg
  C := H.hi/H.lo + H.hi*H.hi + H.hi
  hC := by have := H.hlo; have := H.hhi; positivity
  ratio n := (H.ratio n).trans (mul_le_mul_of_nonneg_right
    (by nlinarith [H.hhi]) (abs_nonneg _))
  noise i n := (H.bound_size i n).2.trans (by
    have := div_pos H.hhi H.hlo
    linarith [H.hhi])
  lip n x y := (H.lip n x y).trans (mul_le_mul_of_nonneg_right
    (by nlinarith [div_pos H.hhi H.hlo]) (norm_nonneg _))
  finite := by
    refine (hs.mul_left (1/2:ℝ)).congr fun n => ?_
    unfold mesh
    ring
  energy := h

include H in
theorem finite_energy (h : Summable (fun n => scale S (n+1) ^ 2))
    (u v : Phase ι) : Class (D.law S u) (D.law S v) :=
  D.sensor.finite_energy (draws ι) H.regular (fun n => (H.step n).ne') h _ H.charge u v

include H in
/-- In every mixed reporting protocol, finite weighted width and divergent
energy force the two-sided test for absolute continuity of fixed launches. -/
theorem comparison (h : ¬ Summable (fun n => scale S (n+1) ^ 2))
    (hs : Summable (fun n => D.mesh n / |scale S (n+1)|)) (u v : Phase ι) :
    (D.law S u ≪ D.law S v ↔ mid S 0 u = mid S 0 v) ∧
    (D.law S v ≪ D.law S u ↔ mid S 0 u = mid S 0 v) := by
  let B := D.budget H h hs
  have hb (p : Phase ι) := D.bounded B rfl p
  have he := D.sensor.equal_midpoint (draws ι) H.regular u v
  exact ⟨⟨D.sensor.necessary (draws ι) B D.causal u v (hb u) (hb v),fun e => (he e).1⟩,
    ⟨fun e => (D.sensor.necessary (draws ι) B D.causal v u (hb v) (hb u) e).symm,
      fun e => (he e).2⟩⟩

/-- Separation uses precisely the finite sums of differences of two
positions that share a possible report, including the grid constraint. -/
theorem separation (h : ¬ Summable (fun n => scale S (n+1) ^ 2))
    (hs : Summable (fun n => D.mesh n / |scale S (n+1)|)) (u v : Phase ι)
    (hd : mid S 0 v - mid S 0 u ∉ (D.cells H.opened).differences) :
    D.law S u ⟂ₘ D.law S v :=
  D.sensor.outside (draws ι) (D.budget H h hs) (D.cells H.opened) u v
    (D.bounded _ rfl u) (D.bounded _ rfl v)
    (D.supported H.regular u) (D.supported H.regular v) hd

theorem equal_level (hm : S.Regular) (u v : Phase ι) (he : mid S 0 u = mid S 0 v) :
    Class (D.law S u) (D.law S v) := D.sensor.equal_midpoint (draws ι) hm u v he

assert_kernel_only finite_energy
assert_kernel_only comparison
assert_kernel_only separation
assert_kernel_only equal_level
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
