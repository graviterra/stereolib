import TetraStereo.Engine.RingRotorSplitStorageEquiv
import Mathlib.MeasureTheory.Function.Floor

/-! # Cartesian nearest-grid ties are absent simultaneously at all saved positions -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} [Fintype ι] {S : Schedule ι}

def lattice (a w : ℝ) (k : ℤ) := a + 2*w*(k:ℝ)

def nearest (a w x : ℝ) := lattice a w ⌊(x-a)/(2*w)+1/2⌋

lemma nearest_meas (a w : ℝ) : Measurable (nearest a w) := by
  unfold nearest lattice
  fun_prop

theorem nearest_strict {a w x : ℝ} (hw : 0 < w)
    (hx : ∀ k : ℤ, x ≠ lattice a w k - w) :
    |x - nearest a w x| < w := by
  let k := ⌊(x-a)/(2*w)+1/2⌋
  have hl : (k:ℝ)-1/2 ≤ (x-a)/(2*w) :=
    sub_le_iff_le_add.mpr (Int.floor_le _)
  have hu : (x-a)/(2*w) < (k:ℝ)+1/2 := by
    have h : (x-a)/(2*w)+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    linarith
  have hh := (le_div_iff₀ (by positivity : 0 < 2*w)).mp hl
  have hh' := (div_lt_iff₀ (by positivity : 0 < 2*w)).mp hu
  change |x - lattice a w k| < w
  have he : lattice a w k - w < x := lt_of_le_of_ne (by unfold lattice; linarith) (hx k).symm
  unfold lattice at *
  rw [abs_lt]
  constructor <;> linarith

/-- At any fixed coordinate, even through coupled Borel force fields,
the finite position law avoids each prescribed point. -/
theorem avoids (hm : S.Regular) (u : Phase ι) (n : ℕ) (i : ι) (y : ℝ) :
    ∀ᵐ w ∂white (ι × ℕ), S.positions u w n i ≠ y := by
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  have h₀ : ∀ᵐ x ∂normal, x ≠ y := by simp [ae_iff]
  have h₁ : ∀ᵐ w ∂white (ι × ℕ), w (i,n) ≠ y :=
    (measurePreserving_eval_infinitePi (fun _ : ι × ℕ => normal) (i,n)).quasiMeasurePreserving.ae h₀
  have h₂ := h₁.filter_mono (pack_class S u hm (n+1)).1.ae_le
  have h₃ := ae_of_ae_map (p := fun w : Kicks ι => w (i,n) ≠ y)
    (pack_meas S u hm (n+1)).aemeasurable h₂
  simpa [pack] using h₃

theorem no_grid_ties (hm : S.Regular) (u : Phase ι) (a : Record ι) (w : ℕ → ℝ) :
    ∀ᵐ z ∂white (ι × ℕ), ∀ n i k, S.positions u z n i ≠ lattice (a n i) (w n) k - w n :=
  ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
    avoids hm u n i (lattice (a n i) (w n) k - w n)

assert_kernel_only nearest_strict
assert_kernel_only no_grid_ties
end TetraStereo.Engine.RingSaddle.Split.Storage
