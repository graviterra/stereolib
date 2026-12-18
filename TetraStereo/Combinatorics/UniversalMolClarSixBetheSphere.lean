import TetraStereo.Combinatorics.UniversalMolClarSixCurveExact

/-! # A one-sphere consequence of the cubical obstruction
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {J : Type*}

abbrev Box (J : Type*) := J → ℝ

theorem borsuk [Fintype J] {g : Box (Option J) → Box J} (c : Continuous g)
    (s : ∀ x, g (-x) = -g x) : ∃ x ≠ (0 : Box (Option J)), g x = 0 := by
  let F (z : Box (Option J) × Box Unit) := z.2 () • g z.1
  have cf : Continuous F := ((continuous_apply ()).comp continuous_snd).smul
    (c.comp continuous_fst)
  have l (x y) : F (-x,y) = -F (x,y) := by simp [F,s]
  have r (x y) : F (x,-y) = -F (x,y) := by simp [F]
  obtain ⟨x,u,y,v,e⟩ := Fan.odd_zero (F := F) Fintype.card_option
    (p := Fintype.card J) (q := 0) (by simp) (by simp) (by simp) cf l r
  have m : y () ≠ 0 := fun h => v (funext (by rintro ⟨⟩; exact h))
  exact ⟨x,u,(smul_eq_zero.mp e).resolve_left m⟩

def tail (x : Box (Option J)) : Box J := fun i => x (some i)

def scale (x : Box (Option J)) := (x none)⁻¹ • tail x

def lift (f : Box J → Box J) (x : Box (Option J)) := x none • f (scale x)

theorem tail_cont : Continuous (tail (J := J)) :=
  continuous_pi fun _ => continuous_apply _

theorem lift_neg (f : Box J → Box J) (x : Box (Option J)) : lift f (-x) = -lift f x := by
  have e : tail (-x) = -tail x := rfl
  simp only [lift,scale,e,Pi.neg_apply,inv_neg,neg_smul,smul_neg,neg_neg]

assert_kernel_only borsuk
end
end TetraStereo.Clar.Six.Bethe
