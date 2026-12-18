import TetraStereo.Combinatorics.UniversalMolClarSixRankBound

/-! # Boolean exponents and exact digit recovery in sums of two words
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {n : ℕ} {H : Type*} [Fintype H]

def ternary (v : Fin n → ℕ) := ∑ i, v i * 3 ^ (i:ℕ)

theorem ternary_step (v : Fin (n+1) → ℕ) :
    ternary v = v 0 + 3 * ternary (fun i : Fin n => v i.succ) := by
  unfold ternary
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fin.val_succ,pow_succ]
  ring

theorem ternary_injective (v w : Fin n → ℕ) (p : ∀ i, v i < 3) (q : ∀ i, w i < 3)
    (h : ternary v = ternary w) : v = w := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [ternary_step,ternary_step w] at h
    have a := p 0
    have b := q 0
    have t := ih (fun i => v i.succ) (fun i => w i.succ)
      (fun i => p _) (fun i => q _) (by omega)
    funext i
    exact Fin.cases (by omega) (fun j => congrFun t j) i

def bitWeight (i : H) := 3 ^ ((Fintype.equivFin H i):ℕ)

def code (v : Curve.Word H) := ∑ i, (v i).toNat * bitWeight i

theorem code_sum (v w : Curve.Word H) :
    code v + code w = ternary (fun i =>
      (v ((Fintype.equivFin H).symm i)).toNat + (w ((Fintype.equivFin H).symm i)).toNat) := by
  unfold code ternary
  rw [←sum_add_distrib]
  apply Fintype.sum_equiv (Fintype.equivFin H)
  intro i
  simp only [Equiv.symm_apply_apply,bitWeight,add_mul]

theorem pair_digits {v w u z : Curve.Word H} (h : code v + code w = code u + code z) (i : H) :
    (v i).toNat + (w i).toNat = (u i).toNat + (z i).toNat := by
  rw [code_sum,code_sum u z] at h
  have b (a c : Bool) : a.toNat + c.toNat < 3 := by cases a <;> cases c <;> decide
  have e := ternary_injective _ _ (fun _ => b _ _) (fun _ => b _ _) h
  simpa using congrFun e (Fintype.equivFin H i)

theorem code_inj : Function.Injective (code (H := H)) := by
  intro v w h
  funext i
  have e := pair_digits (congrArg (fun x => x + code w) h) i
  cases p : v i <;> cases q : w i <;> simp [p,q] at e ⊢

assert_kernel_only pair_digits
assert_kernel_only code_inj
end
end TetraStereo.Clar.Six.Rank
