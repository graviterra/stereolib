import TetraStereo.Gaussian.ShearDyadicEstimate
import TetraStereo.Gaussian.ShearDyadicEval
import TetraStereo.Gaussian.ShearFrames

/-!
# Graviterra — dyadic regularity on every finite set of frame copies

The depth and slot functions are exactly N = n+1 and m = 2N⁴. Repeating
the same polynomial on every component leaves its normalized defect
unchanged. The coefficient reductions use this very same depth.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Filter Polynomial Hat

variable {I : Type} [Fintype I] [Nonempty I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ atTop}

/-- The original shear satisfies the dyadic integer polynomial test. -/
theorem regular_shear (B : Dyadic.Alphabet (gaussian I u hu)) (hd : B.depth = depth) :
    Regular B (stageShear I u hu) := by
  intro p hp
  have h := tendsto (tendsto_add_atTop_nat 1) slots_diverge hp
  apply Tendsto.mono_left _ hu
  apply h.congr
  intro n
  change defect (aeval (U (depth n) (slots n)) (truncate (depth n) p)) =
    defect (finiteEval B (stageShear I u hu) p n)
  rw [finite_eq,hd]
  change _ = defect (aeval (repeatFrame I (U (depth n) (slots n))) (truncate (depth n) p))
  rw [repeatFrame_aeval,defect_repeatFrame]

#print axioms regular_shear

end Graviterra.Shear.DyadicLift
end
