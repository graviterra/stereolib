import TetraStereo.Gaussian.PrimaryMinimum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-!
# Graviterra — compression by an independent coefficient list

The coefficient calculation uses *equations*. An old coefficient relation
has a space of equations over B. Substituting an independent list in an
extension field K takes those rows into the new equation space. Restricting
to a set of coordinate functionals spanning its dual gives the bound,
without assuming that K has finite degree. The second theorem transfers
the bound from invariant relations to every old label.
-/

noncomputable section
namespace Graviterra.Primary
open Module

variable {B K I J : Type*} [Field B] [Field K] [Algebra B K] [Fintype I] [Fintype J]

/-- Collapse the I copies in each coefficient column. -/
def compress (a : I → K) (x : J → I → B) : J → K :=
  fun j => ∑ i, x j i • a i

theorem equations (a : I → K) (ha : LinearIndependent B a)
    (S : Submodule B (J → I → B)) (W : Submodule K (J → K))
    (h : ∀ x ∈ S, compress a x ∈ W) :
    finrank B S ≤ Fintype.card I * finrank K W := by
  classical
  let c : J → W →ₗ[K] K := fun j => (LinearMap.proj j).comp W.subtype
  obtain ⟨κ, g, hg, hspan, hli⟩ := exists_linearIndependent' K c
  letI : Finite κ := Finite.of_injective g hg
  letI := Fintype.ofFinite κ
  have hd : Fintype.card κ ≤ finrank K W := by
    exact hli.fintype_card_le_finrank.trans_eq (Module.finrank_linearMap_self K K W)
  let pick : S →ₗ[B] (I × κ → B) :=
    LinearMap.pi fun t =>
      (LinearMap.proj t.1).comp ((LinearMap.proj (g t.2)).comp S.subtype)
  have hi : Function.Injective pick := by
    intro x y hxy
    let u : W := ⟨compress a x.val, h x.val x.property⟩
    let v : W := ⟨compress a y.val, h y.val y.property⟩
    have he (l : W →ₗ[K] K) (hl : l ∈ Submodule.span K (Set.range (c ∘ g))) :
        l u = l v := by
      induction hl using Submodule.span_induction with
      | mem l hl =>
        obtain ⟨t, rfl⟩ := hl
        change (∑ i, x.val (g t) i • a i) = ∑ i, y.val (g t) i • a i
        exact Finset.sum_congr rfl fun i _ => congrArg (· • a i) (congrFun hxy (i,t))
      | zero => rfl
      | add x y _ _ hx hy => rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy]
      | smul t x _ hx => rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]
    apply Subtype.ext
    funext j i
    have hj := he (c j) (hspan.symm ▸ Submodule.subset_span ⟨j, rfl⟩)
    exact Fintype.linearIndependent_iffₛ.mp ha (x.val j) (y.val j) hj i
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi, Fintype.card_prod] at hb
  exact hb.trans (Nat.mul_le_mul_left _ hd)

namespace Minimum
variable {L G : Type*} [CompleteLattice L]

/-- M measures the restricted old label and C its intersection with
the list graph. The test on fixed labels requires only a field-level
description of their equations and the usual rank-nullity identities. -/
structure Relative (a : I → K) (B J : Type*) [Field B] [Algebra B K] [Fintype J]
    (action : G → L ≃o L) (M C : L → ℝ) where
  modular : ∀ x y, M (x ⊔ y) + M (x ⊓ y) = M x + M y
  super : ∀ x y, C x + C y ≤ C (x ⊔ y) + C (x ⊓ y)
  contM : ContinuousOrder M
  contC : ContinuousOrder C
  nonneg : ∀ x, 0 ≤ M x
  upper : ∃ u, ∀ x, C x ≤ u
  fixedM : ∀ g x, M (action g x) = M x
  fixedC : ∀ g x, C (action g x) = C x
  coeff : ∀ x, (∀ g, action g x = x) →
    ∃ (S : Submodule B (J → I → B)) (W : Submodule K (J → K)) (m : ℝ),
      0 ≤ m ∧ (∀ v ∈ S, compress a v ∈ W) ∧
      M x = (Fintype.card I * (Fintype.card J : ℝ) - finrank B S) * m ∧
      C x = ((Fintype.card J : ℝ) - finrank K W) * m

theorem relative_bound {a : I → K} {action : G → L ≃o L} {M C : L → ℝ}
    (d : Relative a B J action M C) (ha : LinearIndependent B a)
    (r : L → ℝ) (hr : StrictMono r) :
    ∀ x, (Fintype.card I : ℝ) * C x ≤ M x := by
  let s : ℝ := Fintype.card I
  have hs : 0 ≤ s := by unfold s; positivity
  let F := fun x => M x - s * C x
  have hb : BddBelow (Set.range F) := by
    obtain ⟨u, hu⟩ := d.upper
    refine ⟨-s*u, ?_⟩
    rintro _ ⟨x, rfl⟩
    unfold F
    linarith [d.nonneg x, mul_le_mul_of_nonneg_left (hu x) hs]
  have hc : ContinuousOrder F :=
    { up := fun u h => (d.contM.up u h).sub ((d.contC.up u h).const_mul s)
      down := fun u h => (d.contM.down u h).sub ((d.contC.down u h).const_mul s) }
  have hsub (x y : L) : F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y := by
    unfold F
    linarith [d.modular x y, mul_le_mul_of_nonneg_left (d.super x y) hs]
  have hpres (g : G) (x : L) : F (action g x) = F x := by
    simp only [F, d.fixedM, d.fixedC]
  have hinv (x : L) (hx : ∀ g, action g x = x) : 0 ≤ F x := by
    obtain ⟨S,W,m,hm,hv,eM,eC⟩ := d.coeff x hx
    have he : (finrank B S : ℝ) ≤ (Fintype.card I : ℝ) * finrank K W :=
      by exact_mod_cast equations a ha S W hv
    unfold F s
    rw [eM,eC]
    linarith [mul_le_mul_of_nonneg_right he hm]
  exact fun x => sub_nonneg.mp (invariant_test action F r hr hb hc hsub hpres hinv x)

/-- For stable summands the restricted list inequality becomes an
equality, because it is sharp on the joint carrier. -/
theorem equality_of_split {s x y X Y : ℝ}
    (hx : s*x ≤ X) (hy : s*y ≤ Y) (h : s*(x+y) = X+Y) : s*x = X := by
  linarith

end Minimum
end Graviterra.Primary

#print axioms Graviterra.Primary.equations
#print axioms Graviterra.Primary.Minimum.relative_bound
#print axioms Graviterra.Primary.Minimum.equality_of_split
