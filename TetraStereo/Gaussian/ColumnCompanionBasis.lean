import TetraStereo.Gaussian.ColumnCompanionGraph
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Graviterra — building the regular matrices from a finite basis

The extension is any finite subalgebra of the ambient field over the
specified coefficient subfield. Each row gives the coordinates
of a basis element multiplied by the constant.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Module
variable {I E : Type} [Field E] {B : Subfield E} {K : Subalgebra B E}
  (b : Basis I B K)

def entries (i : I) : E := (b i).val

def regular (z : K) (i j : I) : B := b.repr (b i * z) j

theorem independent : LinearIndependent B (entries b) :=
  b.linearIndependent.map' K.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

theorem coordinates [Fintype I] (z : K) : Coordinates (entries b) z.val (regular b z) := by
  intro i
  have eq := congrArg K.val (b.sum_repr (b i * z))
  rw [map_sum] at eq
  exact eq

#print axioms independent
#print axioms coordinates

end Graviterra.ColumnCompanion
end
