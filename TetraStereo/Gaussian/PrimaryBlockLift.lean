import TetraStereo.Gaussian.PrimaryImplement
import TetraStereo.Gaussian.PrimaryProduct

/-!
# Graviterra — weighted block comparisons give simultaneous conjugacy

The common signature and both spaces of tests can vary with the block.
The lifted map intertwines every named operator and therefore also all
linear systems with these coefficients, even when the ranks on the
individual blocks disagree.
-/

noncomputable section
namespace Graviterra.Primary.Block

open MeasureTheory Filter Cardinal
open scoped Cardinal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V W K I J : Type} [AddCommGroup V] [AddCommGroup W] [Field K]
  [Module K V] [Module K W] {κ : Cardinal.{0}}

structure Comparison (A : Block K V I) (B : Block K W I) (F : J → Module.End K V)
    (G : J → Module.End K W) (κ : Cardinal.{0}) (u v : Density μ) (i : I) where
  sig : Signature
  left : Interp sig (A.part i) κ
  right : Interp sig (B.part i) κ
  linear : left.Linear right K
  formula : left.Formula right u v
  size : #(A.part i ⊕ B.part i) ≤ κ
  restriction : ∀ j, ∃ (f : A.part i → A.part i) (g : B.part i → B.part i),
    left.Together right f g ∧ (∀ x, (f x : V) = F j x) ∧ (∀ x, (g x : W) = G j x)

variable {A : Block K V I} {B : Block K W I} {F : J → Module.End K V}
  {G : J → Module.End K W}

theorem Comparison.lift {u v : Density μ} {i : I}
    (C : Comparison A B F G κ u v i) (hκ : ℵ₀ < κ)
    (h : ∀ᵐ x ∂μ, 0 < u.val x ↔ 0 < v.val x) :
    ∃ e : A.part i ≃ₗ[K] B.part i,
      ∀ j (x : A.part i), ∃ y : A.part i, (y : V) = F j x ∧ (e y : W) = G j (e x) := by
  choose f g named hx hy using C.restriction
  obtain ⟨e,ide,_⟩ := C.left.implement C.right C.formula h C.linear hκ C.size f g named
  exact ⟨e, fun j x => ⟨f j x, hx j x, by rw [ide, hy]⟩⟩

/-- In the intended application J indexes both the old algebra and the
added operator. The products are unrestricted, including null blocks. -/
theorem simultaneous {u v : I → Density μ}
    (C : ∀ i, Comparison A B F G κ (u i) (v i) i) (hκ : ℵ₀ < κ)
    (commA : ∀ j i x, A.Q i (F j x) = F j (A.Q i x))
    (commB : ∀ j i x, B.Q i (G j x) = G j (B.Q i x))
    (h : ∀ i, ∀ᵐ x ∂μ, 0 < (u i).val x ↔ 0 < (v i).val x) :
    ∃ e : V ≃ₗ[K] W, (∀ j x, e (F j x) = G j (e x)) ∧
      ∀ {N L : Type} [Fintype N] (indices : L → N → J) (x : N → V),
        (∀ l, ∑ n, F (indices l n) (x n) = 0) ↔
          ∀ l, ∑ n, G (indices l n) (e (x n)) = 0 := by
  choose f hf using fun i => (C i).lift hκ (h i)
  have matchAll (j) : A.Matches B f (F j) (G j) :=
    ⟨commA j,commB j,fun i => hf i j⟩
  refine ⟨A.glue B f,fun j => A.intertwines B f (matchAll j), ?_⟩
  intro N L _ indices x
  exact A.equations B f (fun l n => F (indices l n)) (fun l n => G (indices l n))
    (fun l n => matchAll (indices l n)) x

end Graviterra.Primary.Block

#print axioms Graviterra.Primary.Block.Comparison.lift
#print axioms Graviterra.Primary.Block.simultaneous
