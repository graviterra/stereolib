import TetraStereo.Combinatorics.UniversalMolClarSixLetters

/-! # Reading the signed row on a spin singlet

Only the full-Z and double-X terms survive. The conversion from
stored to physical Z contributes one minus per right spectator.
-/
namespace TetraStereo.Clar.Six
open Finset Quantum MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type*} [DecidableEq I] {H : I → Bool} {a b : I}

def AtPair (H : I → Bool) (a b : I) := ∀ i, H i = true ↔ i = a ∨ i = b

theorem AtPair.choice_eq (h : AtPair H a b) (z : Bits I) :
    choice {Sum.inr a,Sum.inr b} z = setting H z := by
  funext i
  cases i <;> simp [choice,location,setting,pt,h _]

variable [Fintype I] {L : List (Sites I)} {r s : ℕ}
  {A : Ens (Bits I) r} {B : Ens (Bits I) s}

theorem row_formula (ha : Quantum.Invariant A)
    (sites : AtPair H a b) (ab : a ≠ b) (nd : L.Nodup)
    (na : Sum.inr a ∉ L) (nb : Sum.inr b ∉ L) :
    testRow H L (portrait A) = spectatorSign L *
      (read A (matrix (labels ∅ L.toFinset)) + read A (matrix (observation a b L))) := by
  have k := two_words (stored A) nd (Sum.inr_injective.ne ab) na nb
  have e (z : Bits I) :
      read (stored A) (tens (proj ∘ choice {Sum.inr a,Sum.inr b} z)) =
        eval (setting H z) (portrait A) := by
    rw [sites.choice_eq,portrait_grid _ _ (setting_grid _ _)]
  have p := sign_pair nd na nb
  unfold observation at p ⊢
  simp only [e,stored_read,single_cancel ha,mul_zero,add_zero,zero_add,sign_z nd,p,←mul_add] at k
  exact k

theorem row_difference (ha : Quantum.Invariant A) (hb : Quantum.Invariant B) (z : SameZ A B)
    (sites : AtPair H a b) (ab : a ≠ b) (nd : L.Nodup)
    (na : Sum.inr a ∉ L) (nb : Sum.inr b ∉ L) :
    testRow H L (portrait A - portrait B) = spectatorSign L *
      (read A (matrix (observation a b L)) - read B (matrix (observation a b L))) := by
  rw [row_sub,row_formula ha sites ab nd na nb,row_formula hb sites ab nd na nb,
    spectator_eq z,←mul_sub,add_sub_add_left_eq_sub]

assert_kernel_only row_formula
assert_kernel_only row_difference
end
end TetraStereo.Clar.Six
