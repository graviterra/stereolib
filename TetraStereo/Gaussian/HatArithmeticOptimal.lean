import TetraStereo.Gaussian.HatArithmeticSharp
import TetraStereo.Gaussian.HatArithmeticGaussian

/-!
# Graviterra — optimal constants on the Gaussian quotient

The first exterior slot gives the required doubled alphabet at every
stage, for any finite nonempty collection of frames.
-/

namespace Graviterra.Hat.Arithmetic

open Filter

theorem doubled_stage (I : Type) (N m : ℕ) (h : 0 < m) :
    Doubled (I → Shear.Stage N m) := by
  cases m with
  | zero => exact (lt_irrefl _ h).elim
  | succ m => exact blocks I (Shear.Half (Shear.Stage N m))

theorem gaussian_optimal (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Sharp (Shear.gaussian I u hu) (1/2) ∧ Sharp (Shear.gaussian I u hu) 1 := by
  apply sharp (gaussian_dyadic I u hu) (depth_diverges I u hu)
  intro n
  apply doubled_stage I (Shear.depth n) (Shear.slots n)
  exact Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos n) 4)

#print axioms doubled_stage
#print axioms gaussian_optimal

end Graviterra.Hat.Arithmetic
