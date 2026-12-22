import TetraStereo.Gaussian.ScalarRealMeasure
import TetraStereo.Gaussian.ScalarRealCalibration
import TetraStereo.Gaussian.RealDegreeClassification
import TetraStereo.Gaussian.RealDegreeRounding

/-!
# Graviterra — the exact law, integer rounding and prediction

Every ordinary degree receives the two adjacent triangular weights.
The infinite part is unchanged. With an avoiding reference, the reciprocal
of the prediction rate is the lower end of the support.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History
open Set Function Hat ScalarTerms ScalarTable MeasureTheory RealDegree ScalarChain

variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

include hd cl l hx keep

theorem rounding (k : ℕ) :
    (distribution hd cl l hx keep).mass k =
      ∫ d, max (1 - |d - ((k:ℝ)+1)|) 0 ∂law D X hd cl keep :=
  (real_law hd cl keep).rounding _ (sample hd cl hx keep l) k

theorem infinity :
    (distribution hd cl l hx keep).infinity = 1 - (law D X hd cl keep).real univ :=
  (real_law hd cl keep).infinity _ (sample hd cl hx keep l)

theorem avoids_iff :
    Avoids D X ↔ law D X hd cl keep = 0 := by
  rw [avoidance_iff hd cl l hx keep,infinity hd cl l hx keep,sub_eq_self]
  letI := (real_law hd cl keep).finite
  rw [measureReal_eq_zero_iff,Measure.measure_univ_eq_zero]

variable (hu : Admissible D U)
include hu

theorem first_mass (q : ℝ) :
    law D X hd cl keep (Iio q) = 0 ↔ q * rate D X ≤ 1 :=
  ((real_law hd cl keep).zero_iff q).symm.trans (cutoff hd cl hx keep l hu q)

theorem reciprocal (a : 0 < rate D X) (q : ℝ) :
    0 < law D X hd cl keep (Iio q) ↔ 1 / rate D X < q := by
  rw [pos_iff_ne_zero,ne_eq,first_mass hd cl l hx keep hu,not_le,div_lt_iff₀ a]

#print axioms rounding
#print axioms infinity
#print axioms avoids_iff
#print axioms first_mass
#print axioms reciprocal

end Graviterra.ScalarIteration.History
end
