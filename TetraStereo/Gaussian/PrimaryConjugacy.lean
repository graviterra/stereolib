import TetraStereo.Gaussian.PrimaryLocalSupport
import TetraStereo.Gaussian.PrimaryBlockLift

/-!
# Graviterra — conjugacy classification on arithmetic block models

Given the polynomial kernel ranks on all events, classify simultaneous
conjugacy of two block models by equality of essential supports. This does
not require equality of the positive weights. The explicit geometric
hypotheses are the literal ranked event models and arithmetic block data,
with common profiles of finite unary terms. No comparison or conjugacy
between the blocks is postulated.
-/

noncomputable section
namespace Graviterra.Primary.CentralModel

open Polynomial MeasureTheory Filter Cardinal
open scoped Cardinal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {ι V W K J : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W] {κ : Cardinal.{0}}
  {T : Module.End K V} {U : Module.End K W} {E D : Events μ ι}
  {f : ι → K[X]} {pair : Pairwise fun a b => IsCoprime (f a) (f b)}

theorem range_preserved (g : V ≃ₗ[K] W) (h : ∀ v, g (T v) = U (g v)) :
    (LinearMap.range T).map g.toLinearMap = LinearMap.range U := by
  ext
  constructor
  · rintro ⟨_, ⟨v,rfl⟩,rfl⟩
    exact ⟨g v,(h v).symm⟩
  rintro ⟨w,rfl⟩
  obtain ⟨v,rfl⟩ := g.surjective w
  exact ⟨_,⟨v,rfl⟩,h v⟩

variable [Countable ι] [IsFiniteMeasure μ]

/-- The family F includes the hidden operator T, the old event projections,
and any further old maps being fixed. G names the corresponding maps on
the other side. No countability restriction on J is needed. -/
theorem classify (L : CentralModel T E f pair) (R : CentralModel U D f pair)
    (F : J → Module.End K V) (G : J → Module.End K W)
    (named : ∃ j, F j = T ∧ G j = U)
    (events : ∀ s, MeasurableSet s → ∃ j,
      LinearMap.range (F j) = L.event s ∧ LinearMap.range (G j) = R.event s)
    (A : Block K V (Tag ι)) (B : Block K W (Tag ι))
    (C : ∀ i, Block.Comparison A B F G κ (E.family.density μ i) (D.family.density μ i) i)
    (hκ : ℵ₀ < κ)
    (commA : ∀ j i x, A.Q i (F j x) = F j (A.Q i x))
    (commB : ∀ j i x, B.Q i (G j x) = G j (B.Q i x)) :
    (∃ g : V ≃ₗ[K] W, ∀ j x, g (F j x) = G j (g x)) ↔ E.SameSupport D := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨j,hj,hj'⟩ := named
    apply L.necessary R g
    · rw [← hj, ← hj']
      exact h j
    intro s hs
    obtain ⟨l,hl,hl'⟩ := events s hs
    rw [← hl, ← hl']
    exact range_preserved g (h l)
  intro s
  obtain ⟨g,h,_⟩ := Block.simultaneous C hκ commA commB (ae_all_iff.mp s)
  exact ⟨g,h⟩

end Graviterra.Primary.CentralModel

#print axioms Graviterra.Primary.CentralModel.classify
