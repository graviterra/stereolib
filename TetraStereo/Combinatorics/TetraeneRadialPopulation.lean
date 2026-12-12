import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Four tetraene populations from calibrated radial observables

The four class profiles are (M,A) = (0,0), (3,2), (4,2), (4,4) for
all Z, adjacent E, opposite E and all E. The third response is the
within-pose square M², averaged over poses. Given these class responses,
we invert their three means and determine the ambiguity with just two.
The relation of M and A to carbon coordinates, radial histograms and
distance sums is separately derived and tested for the specified poses.
-/

namespace TetraStereo.Combinatorics.TetraeneRadialPopulation

/-- In class order all Z, two adjacent E, two opposite E, all E. -/
@[ext] structure ClassValues where
  allZ : ℚ
  adjacent : ℚ
  opposite : ℚ
  allE : ℚ
  deriving DecidableEq

def ClassValues.total (p : ClassValues) : ℚ := p.allZ + p.adjacent + p.opposite + p.allE

def ClassValues.Nonnegative (p : ClassValues) : Prop :=
  0 ≤ p.allZ ∧ 0 ≤ p.adjacent ∧ 0 ≤ p.opposite ∧ 0 ≤ p.allE

def ClassValues.IsPopulation (p : ClassValues) : Prop := p.total = 1 ∧ p.Nonnegative

def meanM (p : ClassValues) : ℚ := 3*p.adjacent + 4*p.opposite + 4*p.allE
def meanA (p : ClassValues) : ℚ := 2*p.adjacent + 2*p.opposite + 4*p.allE
def meanSquareM (p : ClassValues) : ℚ := 9*p.adjacent + 16*p.opposite + 16*p.allE

/-- The affine inverse before checking feasibility of the supplied means. -/
def decode (m a q : ℚ) : ClassValues :=
  let adjacent := (4*m - q)/3
  let allZ := (4 - m - adjacent)/4
  let allE := a/2 - (1 - allZ)
  ⟨allZ, adjacent, 1 - allZ - adjacent - allE, allE⟩

/-- Unit total and the three observed moments have exactly one solution. -/
theorem fits_iff_decode (p : ClassValues) (m a q : ℚ) :
    (p.total = 1 ∧ meanM p = m ∧ meanA p = a ∧ meanSquareM p = q) ↔
      p = decode m a q := by
  constructor
  · rintro ⟨ht, hm, ha, hq⟩
    unfold ClassValues.total at ht
    unfold meanM at hm
    unfold meanA at ha
    unfold meanSquareM at hq
    apply ClassValues.ext <;> dsimp [decode] <;> linarith
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      dsimp [ClassValues.total, meanM, meanA, meanSquareM, decode] <;> ring

/-- Nonnegativity of the inverse characterizes admissible data, including the boundary. -/
theorem feasible_iff (m a q : ℚ) :
    (∃ p : ClassValues, p.IsPopulation ∧ meanM p = m ∧ meanA p = a ∧ meanSquareM p = q) ↔
      (decode m a q).Nonnegative := by
  constructor
  · rintro ⟨p, ⟨ht, hn⟩, hm, ha, hq⟩
    rwa [(fits_iff_decode p m a q).mp ⟨ht, hm, ha, hq⟩] at hn
  · intro hn
    obtain ⟨ht, hm, ha, hq⟩ := (fits_iff_decode _ m a q).mpr rfl
    exact ⟨_, ⟨ht, hn⟩, hm, ha, hq⟩

/-- Shift along the sole direction invisible to both first moments and total. -/
def shift (p : ClassValues) (t : ℚ) : ClassValues :=
  ⟨p.allZ + t, p.adjacent - 4*t, p.opposite + 2*t, p.allE + t⟩

theorem same_two_means_iff_shift (p r : ClassValues) :
    (r.total = p.total ∧ meanM r = meanM p ∧ meanA r = meanA p) ↔
      ∃ t, r = shift p t := by
  constructor
  · rintro ⟨ht, hm, ha⟩
    unfold ClassValues.total at ht
    unfold meanM at hm
    unfold meanA at ha
    refine ⟨r.allZ - p.allZ, ?_⟩
    apply ClassValues.ext <;> dsimp [shift] <;> linarith
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [ClassValues.total, meanM, meanA, shift] <;> ring

/-- Exact allowable shifts at any normalized reference population. -/
theorem shift_isPopulation_iff (p : ClassValues) (ht : p.total = 1) (t : ℚ) :
    (shift p t).IsPopulation ↔
      -p.allZ ≤ t ∧ t ≤ p.adjacent/4 ∧ -p.opposite/2 ≤ t ∧ -p.allE ≤ t := by
  have same := (same_two_means_iff_shift p (shift p t)).mpr ⟨t, rfl⟩
  have norm : (shift p t).total = 1 := same.1.trans ht
  rw [ClassValues.IsPopulation, and_iff_right norm]
  dsimp [ClassValues.Nonnegative, shift]
  constructor <;> rintro ⟨h₀, h₁, h₂, h₃⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The extra mean distinguishes every point on that line. -/
theorem meanSquareM_shift (p : ClassValues) (t : ℚ) :
    meanSquareM (shift p t) = meanSquareM p + 12*t := by
  dsimp [meanSquareM, shift]
  ring

/-- Population-averaged response for an arbitrary signal constant on each class. -/
def response (p g : ClassValues) : ℚ :=
  p.allZ*g.allZ + p.adjacent*g.adjacent + p.opposite*g.opposite + p.allE*g.allE

theorem response_shift (p g : ClassValues) (t : ℚ) :
    response (shift p t) g = response p g +
      t*(g.allZ - 4*g.adjacent + 2*g.opposite + g.allE) := by
  dsimp [response, shift]
  ring

/-- A class signal is identifiable from the two means exactly when its values satisfy
the radial-shell relation. A pure adjacent-E sample and an explicit mixture test necessity. -/
theorem response_identifiable_iff (g : ClassValues) :
    (∀ p r : ClassValues, p.IsPopulation → r.IsPopulation →
      meanM p = meanM r → meanA p = meanA r → response p g = response r g) ↔
      4*g.adjacent = g.allZ + 2*g.opposite + g.allE := by
  constructor
  · intro h
    let p : ClassValues := ⟨0, 1, 0, 0⟩
    let r : ClassValues := ⟨1/4, 0, 1/2, 1/4⟩
    have hp : p.IsPopulation := by
      dsimp [p, ClassValues.IsPopulation, ClassValues.Nonnegative, ClassValues.total]
      norm_num
    have hr : r.IsPopulation := by
      dsimp [r, ClassValues.IsPopulation, ClassValues.Nonnegative, ClassValues.total]
      norm_num
    have hM : meanM p = meanM r := by norm_num [meanM, p, r]
    have hA : meanA p = meanA r := by norm_num [meanA, p, r]
    have hsignal := h p r hp hr hM hA
    dsimp [p, r, response] at hsignal
    linarith
  · intro hg p r hp hr hM hA
    obtain ⟨t, rfl⟩ := (same_two_means_iff_shift p r).mp
      ⟨hr.1.trans hp.1.symm, hM.symm, hA.symm⟩
    have hz : g.allZ - 4*g.adjacent + 2*g.opposite + g.allE = 0 := by linarith
    rw [response_shift, hz, mul_zero, add_zero]

assert_kernel_only TetraStereo.Combinatorics.TetraeneRadialPopulation.fits_iff_decode
assert_kernel_only TetraStereo.Combinatorics.TetraeneRadialPopulation.feasible_iff
assert_kernel_only TetraStereo.Combinatorics.TetraeneRadialPopulation.same_two_means_iff_shift
assert_kernel_only TetraStereo.Combinatorics.TetraeneRadialPopulation.shift_isPopulation_iff
assert_kernel_only TetraStereo.Combinatorics.TetraeneRadialPopulation.meanSquareM_shift
assert_kernel_only TetraStereo.Combinatorics.TetraeneRadialPopulation.response_shift
assert_kernel_only TetraStereo.Combinatorics.TetraeneRadialPopulation.response_identifiable_iff

end TetraStereo.Combinatorics.TetraeneRadialPopulation
