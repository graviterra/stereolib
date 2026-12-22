import TetraStereo.Gaussian.PrimaryMeets
import TetraStereo.Gaussian.ScalarLift

/-!
# Graviterra — lifting unequal weighted ranks to a vector conjugacy

Only the ranks of finite conjunctions of unary directions have to be
computed on each block. Two arbitrary carriers can have different ranks
and different ambient sets of vectors. The language of arbitrary meets
needed by the arithmetic lifting theorem is constructed here.
-/

noncomputable section
namespace Graviterra.Primary

open MeasureTheory Filter Set ScalarMeets ScalarWitness ScalarFibres ScalarLift Cardinal
open scoped Cardinal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V W J K : Type} [AddCommGroup V] [AddCommGroup W] {κ : Cardinal.{0}}

/-- Finite syntax before adjoining any infinite intersections. -/
structure Signature where
  Pred : Type → Type
  Atom : Type
  direction : ∀ {I : Type}, Pred (Option I) → Atom
  full : ∀ {I : Type}, Pred I
  both : ∀ {I : Type}, Pred I → Pred I → Pred I
  pull : ∀ {I J : Type}, (I → J) → Pred I → Pred J
  drop : ∀ {I : Type}, Pred (Option I) → Pred I

structure Interp (D : Signature) (V : Type) [AddCommGroup V] (κ : Cardinal.{0}) where
  space : Space V κ
  tests : Tests space D.Atom
  ev : ∀ {I : Type}, D.Pred I → Set (I → V)
  label : ∀ {I : Type} [Fintype I] (P : D.Pred I), space.G.label (ev P)
  zero : ∀ {I : Type} [Fintype I] (P : D.Pred I), 0 ∈ ev P
  add : ∀ {I : Type} [Fintype I] (P : D.Pred I) {u v}, u ∈ ev P → v ∈ ev P → u + v ∈ ev P
  diff : ∀ {I : Type} [Fintype I] (P : D.Pred I) {u v}, u ∈ ev P → v ∈ ev P → u - v ∈ ev P
  direction : ∀ {I : Type} [Fintype I] (P : D.Pred (Option I)),
    tests.holds (D.direction P) = vert (ev P)
  full : ∀ {I : Type} [Fintype I], ev (D.full (I := I)) = Set.univ
  both : ∀ {I : Type} [Fintype I] (P Q : D.Pred I), ev (D.both P Q) = ev P ∩ ev Q
  pull : ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → J) (P : D.Pred I) (u : J → V),
    u ∈ ev (D.pull f P) ↔ u ∘ f ∈ ev P
  drop : ∀ {I : Type} [Fintype I] (P : D.Pred (Option I)) (u : I → V),
    u ∈ ev (D.drop P) ↔ ∃ v, plug u v ∈ ev P

namespace Interp
variable {D : Signature} (L : Interp D V κ) (R : Interp D W κ)

/-- A common normalized profile for the ranks of all finite conjunctions. -/
structure Formula (u v : Density μ) where
  d : Finset D.Atom → X → ℝ
  meas : ∀ p, Measurable (d p)
  bounds : ∀ p x, 0 ≤ d p x ∧ d p x ≤ 1
  anti : ∀ p q, p ⊆ q → ∀ x, d q x ≤ d p x
  left : ∀ p, L.space.G.r (L.tests.finite p) = ∫ x, u.val x * d p x ∂μ
  right : ∀ p, R.space.G.r (R.tests.finite p) = ∫ x, v.val x * d p x ∂μ

variable {L R} {u v : Density μ}

theorem Formula.gaps (H : L.Formula R u v) : L.tests.Weighted R.tests u v 1 := by
  intro p q hp
  refine ⟨fun x => H.d p x - H.d q x, (H.meas p).sub (H.meas q), ?_, ?_, ?_⟩
  · exact fun x => ⟨sub_nonneg.mpr (H.anti p q hp x),
      (sub_le_self _ (H.bounds q x).1).trans (H.bounds p x).2⟩
  · rw [H.left, H.left, ← integral_sub (u.weighted (H.meas p) (H.bounds p))
      (u.weighted (H.meas q) (H.bounds q))]
    simp only [mul_sub]
  · rw [H.right, H.right, ← integral_sub (v.weighted (H.meas p) (H.bounds p))
      (v.weighted (H.meas q) (H.bounds q))]
    simp only [mul_sub]

variable (L R)

def language : Language where
  Pred := D.Pred
  Unary := Set D.Atom
  order s t := L.tests.meet s ⊆ L.tests.meet t
  infs := Set.sUnion
  direction P := {D.direction P}
  full := D.full
  both := D.both
  pull := D.pull
  drop := D.drop

def model (order : ∀ a b, L.tests.meet a ⊆ L.tests.meet b ↔
    R.tests.meet a ⊆ R.tests.meet b) : Model L.language W κ where
  G := R.space.G
  sub := R.tests.meet
  ev := R.ev
  ordered := order
  meets := R.tests.meet_sUnion
  unary := R.tests.meet_unary
  label := R.label
  zero := R.zero
  add := R.add
  diff := R.diff
  direction P := (R.tests.meet_singleton _).trans (R.direction P)
  full := R.full
  both := R.both
  pull := R.pull
  drop := R.drop
  compact := R.tests.compact

def Together (F : V → V) (G : W → W) : Prop :=
  ∃ P : D.Pred Bool, (∀ x, x ∈ L.ev P ↔ F (x false) = x true) ∧
    (∀ x, x ∈ R.ev P ↔ G (x false) = x true)

variable [Field K] [Module K V] [Module K W]

structure Linear (K : Type) [Field K] [Module K V] [Module K W] : Prop where
  scalar : ∀ k : K, L.Together R (k • ·) (k • ·)
  sum : ∃ P : D.Pred (Option Bool),
    (∀ x, x ∈ L.ev P ↔ x (some false) + x (some true) = x none) ∧
    (∀ x, x ∈ R.ev P ↔ x (some false) + x (some true) = x none)

theorem implement (H : L.Formula R u v) (support : ∀ᵐ x ∂μ, 0 < u.val x ↔ 0 < v.val x)
    (linear : L.Linear R K) (hκ : ℵ₀ < κ) (size : #(V ⊕ W) ≤ κ)
    (F : J → V → V) (G : J → W → W) (h : ∀ j, L.Together R (F j) (G j)) :
    ∃ g : V ≃ₗ[K] W, (∀ j x, g (F j x) = G j (g x)) ∧
      ∀ {I : Type} [Fintype I] (P : D.Pred I) (x : I → V), x ∈ L.ev P ↔ g ∘ x ∈ R.ev P := by
  let A := L.model L (fun _ _ => Iff.rfl)
  let B := L.model R (H.gaps.order support)
  have lin : LinearLanguage A B K := ⟨linear.scalar,linear.sum⟩
  obtain ⟨g, hg, e⟩ := ScalarLift.lift A B K lin hκ size F G h
  exact ⟨g,e,hg⟩

end Interp
end Graviterra.Primary

#print axioms Graviterra.Primary.Interp.Formula.gaps
#print axioms Graviterra.Primary.Interp.model
#print axioms Graviterra.Primary.Interp.implement
