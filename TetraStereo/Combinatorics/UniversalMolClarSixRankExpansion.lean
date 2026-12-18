import TetraStereo.Combinatorics.UniversalMolClarSixRankProject

/-! # A sharp nine-over-four sumset expansion by a Boolean square
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


def pickBit (x : Bool) (u : Fin 3) := if u = 2 then !x else x

def flag (x : Bool) (u : Fin 3) := if u = 2 then x else decide (u = 1)

theorem decode : ∀ x y : Bool, ∀ u v : Fin 3,
    x.toNat + (pickBit x u).toNat = y.toNat + (pickBit y v).toNat →
    flag x u = flag y v → x = y ∧ u = v := by decide

variable {I H : Type*} [Fintype H]

theorem expansion [Fintype I] (w : I → Curve.Word H)
    (g : Function.Injective (fun i => code (w i)))
    (b : Bool → Bool → ℕ)
    (u : ∀ x y, ∃ z : Curve.Word H, code z = b x y)
    (a : b false false ≠ b true false) (c : b false false ≠ b false true)
    (e : b false false + b true true = b true false + b false true)
    (S : Finset ℕ) (m : ∀ i x y, code (w i) + b x y ∈ S) :
    9 * Fintype.card I ≤ 4 * S.card := by
  obtain ⟨j,k,r,f,p,q⟩ := square b u a c e
  let y (i : I) (l n : Fin 3) := r (pickBit (w i j) l) (pickBit (w i k) n)
  have h (i : I) (l n : Fin 3) : code (w i) + code (y i l n) ∈ S := by
    obtain ⟨s,t,d⟩ := f (pickBit (w i j) l) (pickBit (w i k) n)
    exact d.symm ▸ m i s t
  let P : I × Fin 3 × Fin 3 → S × Bool × Bool := fun ⟨i,l,n⟩ =>
    (⟨_,h i l n⟩,flag (w i j) l,flag (w i k) n)
  have z : Function.Injective P := by
    rintro ⟨i,l,n⟩ ⟨i',l',n'⟩ d
    have b₁ : code (w i) + code (y i l n) = code (w i') + code (y i' l' n') :=
      congrArg (fun t => t.1.val) d
    obtain ⟨v,rfl⟩ := decode (w i j) (w i' j) l l'
      (by simpa only [y,p] using pair_digits b₁ j) (congrArg (fun t => t.2.1) d)
    obtain ⟨s,rfl⟩ := decode (w i k) (w i' k) n n'
      (by simpa only [y,q] using pair_digits b₁ k) (congrArg (fun t => t.2.2) d)
    have t : y i l n = y i' l n := by unfold y;rw [v,s]
    rw [t] at b₁
    rw [g (Nat.add_right_cancel b₁)]
  have d := Fintype.card_le_of_injective P z
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] at d
  omega

assert_kernel_only expansion
end
end TetraStereo.Clar.Six.Rank
