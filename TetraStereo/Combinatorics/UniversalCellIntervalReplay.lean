import TetraStereo.Combinatorics.UniversalCellIntervalPeak

/-!
# One symbolic spectrum for infinitely many ceilings

Check the complete output formula for a quadratic peak, including
the exact threshold. An upper bound alone and a low proposal fail.
-/

namespace TetraStereo.Combinatorics.Universal.Cell.IntervalReplay

open Energy.Interval

def quadratic := 1 - z*z
def atLeastOne : Formula Unit := .le (.rat 1) (.var ())

def exampleRun := peakSpectrumM .top quadratic (-1) 1 1

#guard exampleRun.out = atLeastOne
#guard exampleRun.steps = 1019923
#guard !peakCheck .top quadratic (-1) 1 2
#guard !peakCheck .top quadratic (-1) 1 (999/1000)

/-- A peak whose unique location in [1,2] is irrational. -/
def irrationalPeak := 1 - (z*z-2)*(z*z-2)

#guard peakSpectrum .top irrationalPeak 1 2 1 = atLeastOne

theorem irrationalPeak_spectrum (a : ℝ) :
    a ∈ ray (intervalSpectrum .top irrationalPeak 1 2) ↔ 1 ≤ a := by
  rw [intervalSpectrum_all]
  constructor
  · intro h
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hm : Real.sqrt 2 ∈ Set.uIcc ((1:ℚ):ℝ) ((2:ℚ):ℝ) := by
      norm_num [Set.mem_uIcc]
      nlinarith [Real.sqrt_nonneg 2]
    have he := (h (Real.sqrt 2) hm).2
    norm_num [irrationalPeak,z,← sq,hs] at he
    exact he
  intro ha t _
  refine ⟨trivial,?_⟩
  norm_num [irrationalPeak,z]
  exact ha.trans (le_add_of_nonneg_right (mul_self_nonneg _))

assert_kernel_only irrationalPeak_spectrum

end TetraStereo.Combinatorics.Universal.Cell.IntervalReplay
