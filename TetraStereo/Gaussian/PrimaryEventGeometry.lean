import TetraStereo.Gaussian.PrimaryEventLists
import TetraStereo.Gaussian.PrimaryOrbitGeometry

/-!
# Graviterra — deriving the local lists from event geometry

For a single old pencil take its chain spaces in the old tuple lattice.
On each positive-measure event assume the ordinary tuple geometry with
its unnormalized rank. The two relevant ranks are integrals of the two
observed densities. This supplies the entire list hypothesis of the
local residual comparison almost everywhere, even if exceptional sets
differ between pencils. No continuity hypothesis on the point ranks
is used. The field may come from ResidualCarrier.field.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open MeasureTheory Filter Companion
attribute [local instance] OrbitGeometry.lattice

variable {K V W F X : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {A J : V →ₗ[K] W} {Z G : Submodule K V} {T : Module.End K V}
  {D : OrbitField T G F} [MeasurableSpace X] {μ : Measure X}

def labelMass (A J : V →ₗ[K] W) (Z G : Submodule K V) (n : ℕ) (R : Ranks A J) :=
  R.inputs n (chainSpace A J Z n ⊓ box G n)

def graphMass (A J : V →ₗ[K] W) (Z G : Submodule K V) (T : Module.End K V)
    (n : ℕ) (R : Ranks A J) :=
  R.r ((chainSpace A J Z n).comap (orbit T n) ⊓ G)

structure EventGeometry (D : OrbitField T G F) (Z : Submodule K V)
    (R : X → Ranks A J) (μ : Measure X) where
  event : Set X → Ranks A J
  geom : ∀ s, MeasurableSet s → 0 < μ.real s → ∀ n, OrbitGeometry (event s) D n
  contains : ∀ s hs pos n, ∃ x, (geom s hs pos n).I.old x = chainSpace A J Z n
  intM : ∀ n, Integrable (fun x => labelMass A J Z G n (R x)) μ
  intC : ∀ n, Integrable (fun x => graphMass A J Z G T n (R x)) μ
  readM : ∀ s, MeasurableSet s → ∀ n, labelMass A J Z G n (event s) =
    ∫ x in s, labelMass A J Z G n (R x) ∂μ
  readC : ∀ s, MeasurableSet s → ∀ n, graphMass A J Z G T n (event s) =
    ∫ x in s, graphMass A J Z G T n (R x) ∂μ

namespace EventGeometry
variable {R : X → Ranks A J}

def lists (E : EventGeometry D Z R μ) (n : ℕ) :
    EventLists K μ n (fun x => labelMass A J Z G n (R x)) (fun x => graphMass A J Z G T n (R x)) where
  old := E.intM n
  new := E.intC n
  event s hs pos := by
    rw [← E.readM s hs n,← E.readC s hs n]
    exact OrbitGeometry.lists (E.geom s hs pos) (E.contains s hs pos) n

theorem localize [IsFiniteMeasure μ] (E : EventGeometry D Z R μ) :
    ∀ᵐ x ∂μ, Nonempty (∀ n, (E.lists n).fibre x) :=
  EventLists.all E.lists

end EventGeometry
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.EventGeometry.lists
#print axioms Graviterra.Primary.Chain.EventGeometry.localize
