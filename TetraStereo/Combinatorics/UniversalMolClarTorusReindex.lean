import TetraStereo.Combinatorics.UniversalMolClarTorusDiskFiber

/-! # Removing the one-block product coordinates

This is a literal relabeling of the fifty physical spins. It transports
all common rotation tests and all labelled Z probabilities.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply)
variable {r t : ℕ}

def original : State 1 ≃ Circle.State :=
  (separateBlocks 1).trans (Equiv.funUnique _ _)

theorem original_apply (x : State 1) : original x = slice x 0 := rfl

def rename (A : Ens Circle.State r) : Ens (State 1) r := fun x => A (original x)
def unname (A : Ens (State 1) r) : Ens Circle.State r := fun x => A (original.symm x)

@[simp] theorem unname_rename (A : Ens Circle.State r) : unname (rename A) = A := by
  funext x
  simp [unname,rename]

@[simp] theorem rename_unname (A : Ens (State 1) r) : rename (unname A) = A := by
  funext x
  simp [unname,rename]

theorem rename_target :
    rename (Circle.ensemble 1) = prepare (vector oneWeight) := by
  rw [prepare_pure]
  exact funext fun x => funext fun _ => (one_amplitude x).symm

theorem rename_same (A : Ens Circle.State r) (B : Ens Circle.State t) :
    SameZ (rename A) (rename B) ↔ SameZ A B := by
  constructor
  · intro h x
    obtain ⟨y,rfl⟩ := original.surjective x
    exact h y
  · exact fun h x => h _

theorem rename_rotation (U : Obs Bool) (x y : State 1) :
    power (Sites (Idx 1)) U x y = power Circle.Position U (original x) (original y) := by
  simp only [power,tens,Fintype.prod_sum_type,Idx,Fintype.prod_prod_type,Fintype.prod_unique]
  rfl

theorem rename_encode (A : Ens Circle.State r) (U : Obs Bool) :
    encode (power (Sites (Idx 1)) U) (rename A) =
      rename (encode (power Circle.Position U) A) := by
  funext x j
  unfold encode rename lift ket
  dsimp only
  rw [← Equiv.sum_comp original]
  exact sum_congr rfl fun _ _ => by rw [rename_rotation]

theorem rename_total (A : Ens Circle.State r) :
    Support.TotalSinglet (rename A) ↔ Support.TotalSinglet A := by
  constructor
  · intro h U d o
    have m := h U d o
    rw [rename_encode] at m
    exact Function.LeftInverse.injective unname_rename m
  intro h U d o
  rw [rename_encode,h U d o]

def toOriginal (M : Matrix (State 1) (State 1) ℂ) : Matrix Circle.State Circle.State ℂ :=
  M.submatrix original.symm original.symm

theorem toOriginal_density (A : Ens (State 1) r) :
    toOriginal (density A) = density (unname A) := rfl

theorem toOriginal_injective : Function.Injective toOriginal := by
  intro M N e
  ext x y
  have t := Matrix.ext_iff.mpr e (original x) (original y)
  simpa [toOriginal] using t

theorem toOriginal_continuous : Continuous toOriginal := by
  apply continuous_matrix
  intro x y
  simp only [toOriginal,Matrix.submatrix_apply]
  fun_prop

assert_kernel_only rename_target
assert_kernel_only rename_rotation
assert_kernel_only rename_total
assert_kernel_only toOriginal_injective
end
end TetraStereo.Clar.Torus
