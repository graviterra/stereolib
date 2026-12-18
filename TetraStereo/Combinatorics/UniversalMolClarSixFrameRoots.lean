import TetraStereo.Combinatorics.UniversalMolClarSixFramePaired

/-! # Imaginary points and upper-half-plane square roots
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Complex
variable {S : Finset ℂ} {n : ℕ}

def root (z : ℂ) : ℂ :=
  let x := (IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)).choose
  if 0 < x.im then x else -x

theorem root_square (z : ℂ) : root z ^ 2 = z := by
  unfold root
  dsimp only
  have h := (IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)).choose_spec
  split
  · exact h
  rw [neg_sq]; exact h

theorem root_inj : Function.Injective root :=
  fun x y e => (root_square x).symm.trans ((congrArg (fun z => z^2) e).trans (root_square y))

theorem root_above {z : ℂ} (p : 0 < z.im) : 0 < (root z).im := by
  have e : (root z).im ≠ 0 := by
    intro t
    rw [←root_square z,pow_two,Complex.mul_im] at p
    simp [t] at p
  refine lt_of_le_of_ne ?_ e.symm
  unfold root
  dsimp only
  split
  · exact le_of_lt (by assumption)
  rw [Complex.neg_im]
  linarith

def upright (n : ℕ) := univ.image (fun j : Fin n => ((j.val : ℂ) + 1)*I)

theorem upright_card (n : ℕ) : (upright n).card = n := by
  have u : Function.Injective (fun j : Fin n => ((j.val : ℂ) + 1)*I) := by
    intro i j h
    apply Fin.ext
    exact Nat.cast_injective (R := ℂ) (add_right_cancel (mul_right_cancel₀ Complex.I_ne_zero h))
  rw [upright,card_image_of_injective _ u,card_univ,Fintype.card_fin]

theorem upright_above (n : ℕ) : Above (upright n) := by
  intro z m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  simp
  positivity

theorem upright_neg {z : ℂ} (m : z ∈ upright n) : conj z = -z := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  simp

theorem upright_disjoint (n : ℕ) (p : Above S) : Disjoint (upright n) (S.image root) := by
  apply disjoint_left.mpr
  intro z u v
  obtain ⟨x,h,rfl⟩ := mem_image.mp v
  have e : conj x = x := by
    calc
      _ = (conj (root x))^2 := by rw [←map_pow,root_square]
      _ = x := by rw [upright_neg u,neg_sq,root_square]
  have q := congrArg Complex.im e
  rw [Complex.conj_im] at q
  linarith [p _ h]

assert_kernel_only root_square
assert_kernel_only upright_disjoint
end
end TetraStereo.Clar.Six.Frame
