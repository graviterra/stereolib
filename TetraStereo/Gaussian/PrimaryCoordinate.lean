import TetraStereo.Gaussian.PrimaryFrame
import TetraStereo.Gaussian.PrimaryHarness

/-!
# Graviterra — realizing the exact probe count on homogeneous coordinates

A common old coordinate subdivision per finite schedule suffices. The
ambient operator pair acts as the same pair on each coordinate and the
rank records coordinate counts. We derive the packing equivalence and
the two intertwining identities, including zero-width stages.
-/

noncomputable section
namespace Graviterra.Primary.Packing
open Polynomial Chain
variable {K P V Q ι I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
  {T U : Module.End K V} {A B : Module.End K P} {R : Ranked T} {a h d : ℕ}

theorem count_coordinates [Fintype I] {W : I → Wire K V} {c : I → ℕ}
    (unit : ∀ j, (a:ℝ) * R.r (W j).space * d = c j)
    (total : (∑ j, width R a (W j)) = (h:ℝ)) :
    Fintype.card (Fin h × Fin d) = Fintype.card (Wire.Cells W c) := by
  simp only [Wire.Cells,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  have count : (h:ℝ) * d = ∑ i, ((W i).n + 1 : ℝ) * c i := by
    rw [← total,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← unit,width]
    ring
  exact_mod_cast count

variable [DecidableEq ι] {m : Multiset ι} {f : ι → Sample K}
  {L : ∀ i, Split R (f i) a (m.count i)}

structure Coordinates (L : ∀ i, Split R (f i) a (m.count i)) (U : Module.End K V)
    (A B : Module.End K P) (Q : Type*) [AddCommGroup Q] [Module K Q] where
  sl : ∀ i x, x ∈ (L i).left → U x ∈ (L i).left
  sr : ∀ i x, x ∈ (L i).right → U x ∈ (L i).right
  size : ℕ
  count : Slots m → ℕ
  wire : P ≃ₗ[K] (Fin size → Q)
  parts : ∀ j, (stages f m L j).space ≃ₗ[K] (Fin (count j) → Q)
  unit : ∀ j, (a:ℝ) * R.r (stages f m L j).space * size = count j
  left : Module.End K Q
  right : Module.End K Q
  given : Wire.homogeneous parts wire T A left
  base : Wire.homogeneous parts wire U B right

namespace Coordinates
variable (D : Coordinates L U A B Q)

def order (ha : 0 < a) : Fin m.card × Fin D.size ≃ Wire.Cells (stages f m L) D.count :=
  Fintype.equivOfCardEq (count_coordinates D.unit (stages_width f m L ha))

def embed (ha : 0 < a) :
    Wire.domain (stages f m L) ≃ₗ[K] (⊤ : Submodule K (Fin m.card → P)) :=
  Wire.frame D.parts D.wire (D.order ha)

theorem actual (ha : 0 < a) : Equivariant f m L (D.embed ha) A T :=
  Wire.frame_equivariant D.parts D.wire (D.order ha) D.given

theorem generic (ha : 0 < a) : Equivariant f m L (D.embed ha) B U :=
  Wire.frame_equivariant D.parts D.wire (D.order ha) D.base

theorem realize (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p) (ha : 0 < a)
    (free : ∀ i k, level (aeval U (f i).p) k = ⊥) :
    a * R.r (Wire.packed (stages f m L) (D.embed ha) A) =
      Prices.payoff ((R.law (fun i => (f i).p) pair).gain (fun i => (f i).n+1) a) m ∧
    Wire.packed (stages f m L) (D.embed ha) B = ⊥ :=
  (Packing.realize f m L pair ha D.sl D.sr free (D.embed ha) A B (D.actual ha) (D.generic ha)).2

end Coordinates
end Graviterra.Primary.Packing

#print axioms Graviterra.Primary.Packing.count_coordinates
#print axioms Graviterra.Primary.Packing.Coordinates.actual
#print axioms Graviterra.Primary.Packing.Coordinates.generic
#print axioms Graviterra.Primary.Packing.Coordinates.realize
