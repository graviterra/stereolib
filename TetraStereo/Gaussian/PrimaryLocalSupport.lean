import TetraStereo.Gaussian.PrimaryDisintegrate
import TetraStereo.Gaussian.PrimarySupport
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Graviterra — necessity of equality of local supports

An arbitrary linear intertwiner carrying each old event subspace to the
corresponding event subspace preserves the essential supports of all block
weights at once. Only the two *individual* realizations use ranks. The
intertwiner need not be continuous or isometric for those ranks.
-/

noncomputable section
namespace Graviterra.Primary
open Polynomial MeasureTheory Filter

variable {X ι K V W : Type*} [MeasurableSpace X] {μ : Measure X}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

abbrev Tag (ι : Type*) := Option (ι × ℕ)

def Weights.read (w : Weights ι) : Tag ι → ℝ
  | none => w.generic
  | some q => w.atom q.1 q.2

theorem Weights.read_nonneg (w : Weights ι) (i : Tag ι) : 0 ≤ w.read i := by
  cases i with
  | none => exact w.generic_nonneg
  | some q => exact w.nonneg _ _

def Family.density [Countable ι] (F : Family X ι) (μ : Measure X) [IsFiniteMeasure μ] :
    Tag ι → Density μ
  | none => F.genericDensity μ
  | some q => F.finiteDensity μ q

namespace Events
variable (E D : Events μ ι) [IsFiniteMeasure μ] [Countable ι]

theorem read_event {s : Set X} (hs : MeasurableSet s) (i : Tag ι) :
    (∫ x in s, (E.family.density μ i).val x ∂μ) =
      μ.real s * (E.restricted s).weights.read i := by
  cases i with
  | none => exact E.generic_event hs
  | some q => exact E.finite_event hs q

def SameSupport : Prop :=
  ∀ᵐ x ∂μ, ∀ i : Tag ι,
    0 < (E.family.density μ i).val x ↔ 0 < (D.family.density μ i).val x

theorem sameSupport_iff : E.SameSupport D ↔
    ∀ s, MeasurableSet s → μ.real s ≠ 0 → ∀ i : Tag ι,
      0 < (E.restricted s).weights.read i ↔ 0 < (D.restricted s).weights.read i := by
  have z (a : Weights ι) (i : Tag ι) : 0 < a.read i ↔ a.read i ≠ 0 :=
    (a.read_nonneg i).lt_iff_ne.trans ne_comm
  rw [SameSupport, ae_all_iff]
  constructor
  · intro h s hs ne i
    have e := ((E.family.density μ i).positivity_iff (D.family.density μ i)).mp (h i) s hs
    rw [E.read_event hs, D.read_event hs, mul_eq_zero, mul_eq_zero,
      or_iff_right ne, or_iff_right ne] at e
    rw [z, z]
    exact not_congr e
  intro h i
  apply ((E.family.density μ i).positivity_iff (D.family.density μ i)).mpr
  intro s hs
  rw [E.read_event hs, D.read_event hs, mul_eq_zero, mul_eq_zero]
  by_cases ne : μ.real s = 0
  · simp only [ne, true_or]
  have d := h s hs ne i
  rw [z, z, ne_eq, ne_eq, not_iff_not] at d
  exact or_congr Iff.rfl d

end Events

structure CentralModel (T : Module.End K V) (E : Events μ ι) (f : ι → K[X])
    (pair : Pairwise fun a b => IsCoprime (f a) (f b)) where
  event : Set X → Submodule K V
  stable : ∀ s, ∀ v ∈ event s, T v ∈ event s
  ranked : ∀ s, MeasurableSet s → μ.real s ≠ 0 → Ranked (T.restrict (stable s))
  strict : ∀ s hs ne, (ranked s hs ne).Strict
  literal : ∀ s hs ne, (ranked s hs ne).Infima ι
  law : ∀ s hs ne, E.restricted s = (ranked s hs ne).law f pair

namespace CentralModel
variable {T : Module.End K V} {U : Module.End K W} {E D : Events μ ι}
  {f : ι → K[X]} {pair : Pairwise fun a b => IsCoprime (f a) (f b)}
  (A : CentralModel T E f pair) (B : CentralModel U D f pair)

theorem necessary [IsFiniteMeasure μ] [Countable ι] (g : V ≃ₗ[K] W)
    (inter : ∀ x, g (T x) = U (g x))
    (events : ∀ s, MeasurableSet s → (A.event s).map g.toLinearMap = B.event s) :
    E.SameSupport D := by
  apply (E.sameSupport_iff D).mpr
  intro s hs ne i
  let e := g.ofSubmodules _ _ (events s hs)
  have h : ∀ x, e (T.restrict (A.stable s) x) = U.restrict (B.stable s) (e x) :=
    fun x => Subtype.ext (inter x)
  rw [A.law s hs ne, B.law s hs ne]
  cases i with
  | none =>
    exact Conjugacy.generic e h _ _ (A.strict s hs ne) (B.strict s hs ne)
      (A.literal s hs ne) (B.literal s hs ne) f pair
  | some q =>
    exact Conjugacy.atoms e h (A.ranked s hs ne) (B.ranked s hs ne)
      (A.strict s hs ne) (B.strict s hs ne) (f q.1) q.2

end CentralModel
end Graviterra.Primary

#print axioms Graviterra.Primary.Events.sameSupport_iff
#print axioms Graviterra.Primary.CentralModel.necessary
