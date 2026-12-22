import TetraStereo.Gaussian.HatArithmeticCommutator
import Mathlib.Data.Fintype.Card

/-!
# Graviterra — finite commutator counting

Double count pairs (C,x) with [B,C]x = 0. The fixed-vector cost for
divisibility by 2^k is at most the size of the 2^k-torsion subgroup.
The vectors charged to this k are in the image of 2^k, so all costs
for that k sum to at most the size of the alphabet.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open scoped Classical

variable {A : Type} [AddCommGroup A] {N : ℕ}

theorem finite_ends (A : Type) [AddCommGroup A] [Finite A] : Finite (AddMonoid.End A) :=
  Finite.of_injective (fun f : AddMonoid.End A => (f : A → A))
    (fun _ _ h => AddMonoidHom.ext (congrFun h))

def countOn (P : AddSubgroup A) (n : ℕ) (x : A) := if x ∈ P then n else 0

lemma sum_on [Fintype A] (P : AddSubgroup A) (n : ℕ) :
    (∑ x : A, countOn P n x) = Nat.card P * n := by
  unfold countOn
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  congr 1
  change _ = Nat.card {x : A // x ∈ P}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

variable [Fintype A] [Fintype (AddMonoid.End A)]

theorem exchange_count (B : AddMonoid.End A) :
    (∑ C, Nat.card (comm B C).ker) = ∑ x, Nat.card (atVector B x).ker := by
  calc
    (∑ C, Nat.card (comm B C).ker) =
        ∑ C, ∑ x : A, countOn (comm B C).ker 1 x := by
          simp_rw [sum_on,mul_one]
    _ = ∑ x, ∑ C : AddMonoid.End A, countOn (atVector B x).ker 1 C := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun C _ => ?_
      unfold countOn
      split_ifs with hx hC hC
      · rfl
      · exact (hC hx).elim
      · exact (hx hC).elim
      · rfl
    _ = _ := by simp_rw [sum_on,mul_one]

theorem collision (f : Free N A) (B : AddMonoid.End A) {a : ℤ} (ha : Best B a) :
    discrepancy B a * (∑ C, Nat.card (comm B C).ker) ≤
      (N+1) * Nat.card A * Nat.card (AddMonoid.End A) := by
  let D : Fin (N+1) → AddMonoid.End A := fun k => ((2^k.val : ℕ) : AddMonoid.End A)
  let w (k : Fin (N+1)) := Nat.card (D k).ker * Nat.card (AddMonoid.End A)
  rw [exchange_count,Finset.mul_sum]
  calc
    _ ≤ ∑ x : A, ∑ k, countOn (D k).range (w k) x := by
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨k,hx,hk⟩ := vector_test f B ha x
      refine (Nat.mul_le_mul_right _ hk).trans ?_
      have he : (Nat.card (D k).ker * Nat.card (atVector B x).range) *
          Nat.card (atVector B x).ker = w k := by
        rw [mul_assoc,← cardinal]
      rw [he]
      have hl := Finset.single_le_sum (f := fun j => countOn (D j).range (w j) x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have he' : countOn (D k).range (w k) x = w k := if_pos hx
      exact he'.symm.trans_le hl
    _ = _ := by
      rw [Finset.sum_comm]
      have hx (k : Fin (N+1)) :
          (∑ x : A, countOn (D k).range (w k) x) =
            Nat.card A * Nat.card (AddMonoid.End A) := by
        rw [sum_on]
        unfold w
        rw [← mul_assoc,← cardinal]
      simp only [hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

theorem witness (f : Free N A) (B : AddMonoid.End A) {a : ℤ} (ha : Best B a) :
    ∃ C, discrepancy B a ≤ (N+1) * Nat.card (comm B C).range := by
  by_contra! h
  have he (C : AddMonoid.End A) :
      (N+1) * Nat.card A < discrepancy B a * Nat.card (comm B C).ker := by
    rw [cardinal (comm B C),← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (h C) Nat.card_pos
  have hl := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun C _ => he C)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum,
    ← Nat.card_eq_fintype_card,mul_comm] at hl
  exact (collision f B ha).not_gt hl

#print axioms exchange_count
#print axioms collision
#print axioms witness

end Graviterra.Hat.Arithmetic
