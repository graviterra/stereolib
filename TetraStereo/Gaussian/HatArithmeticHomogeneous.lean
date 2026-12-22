import TetraStereo.Gaussian.HatArithmeticAutomorphism
import TetraStereo.Gaussian.HatArithmeticSplit

/-!
# Graviterra — automorphic homogeneity over the arithmetic center

Two finite tuples can be interchanged in the sense that one can be
sent to the other by a center-linear automorphism precisely when
their homogeneous scalar equations coincide. This concerns individual
tuples and ordinary linear automorphisms over the full center.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  {I : Type} [Fintype I]

local instance (priority := high) byCenter : Module (Center S) (Space S) := action S

include d hn in
theorem homogeneous (x y : I → Space S) :
    (∃ E : Space S ≃ₗ[Center S] Space S, E ∘ x = y) ↔
      ∀ a : I → Center S, row x a = 0 ↔ row y a = 0 := by
  letI := center_local d hn
  have h : Split (Center S) (Space S) := splitting d hn
  exact h.automorphism (tests d hn) x y

theorem gaussian_homogeneous (J : Type) [Fintype J] [Nonempty J]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian J u hu
    letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
    ∀ x y : I → Space G,
      (∃ E : Space G ≃ₗ[Center G] Space G, E ∘ x = y) ↔
        ∀ a : I → Center G, row x a = 0 ↔ row y a = 0 := by
  let G := Shear.gaussian J u hu
  letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
  exact homogeneous (gaussian_dyadic J u hu) (depth_diverges J u hu)

#print axioms homogeneous
#print axioms gaussian_homogeneous

end Graviterra.Hat.Arithmetic.Vectors
