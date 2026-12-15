import TetraStereo.Combinatorics.UniversalOrbitTensorRank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three continuation sets can have rank two

The relation i ≠ j on three labels has three distinct nonempty rows.
They overlap. The matrix has rank three when two is invertible and
rank two when two vanishes. No field-dependent rank loss is possible
for a rectangular relation.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
namespace OffDiagonal

def relation (i j : Fin 3) := i ≠ j

theorem overlaps : ¬ Rect relation := by
  intro h
  exact h 0 1 2 0 (by unfold relation; decide) (by unfold relation; decide)
    (by unfold relation; decide) rfl

theorem count : Nat.card ↥(support relation) = 3 := by
  have row (i : Fin 3) : {j | relation i j} ∈ support relation := by
    refine ⟨?_,i,rfl⟩
    by_cases h : i = 0
    · exact ⟨1,by subst i; exact (by decide : (0 : Fin 3) ≠ 1)⟩
    exact ⟨0,h⟩
  let F : Fin 3 → support relation := fun i => ⟨_,row i⟩
  have bij : Function.Bijective F := by
    constructor
    · intro i j e
      by_contra ne
      exact ((Set.ext_iff.mp (congrArg Subtype.val e) j).mp ne) rfl
    intro s
    obtain ⟨i,e⟩ := s.property.2
    exact ⟨i,Subtype.ext e.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij),Nat.card_fin]

variable (K : Type) [Field K]

theorem lower : 2 ≤ (incidence relation K).rank := by
  let P : Matrix (Fin 2) (Fin 3) K := Matrix.of fun i j => if i.val = j.val then 1 else 0
  let Q : Matrix (Fin 3) (Fin 2) K := Matrix.of fun i j => if i.val+j.val = 1 then 1 else 0
  have minor : P * incidence relation K * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P,Q,incidence,relation,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]
  have h := (Matrix.rank_mul_le_left (P * incidence relation K) Q).trans
    (Matrix.rank_mul_le_right P (incidence relation K))
  rwa [minor,Matrix.rank_one,Fintype.card_fin] at h

theorem rank_two (h : (2 : K) = 0) : (incidence relation K).rank = 2 := by
  let A : Matrix (Fin 3) (Fin 2) K :=
    Matrix.of fun i j => if i.val = 2 ∨ i.val = j.val then 1 else 0
  let B : Matrix (Fin 2) (Fin 3) K := Matrix.of fun i j => if i.val = j.val then 0 else 1
  have fac : incidence relation K = A * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,B,incidence,relation,Matrix.mul_apply,Fin.sum_univ_succ]
    exact h.symm
  refine le_antisymm ?_ (lower K)
  rw [fac]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)

theorem rank_three (h : (2 : K) ≠ 0) : (incidence relation K).rank = 3 := by
  let C : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j =>
    if i = j then -(2 : K)⁻¹ else (2 : K)⁻¹
  have double : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by rw [← two_mul,mul_inv_cancel₀ h]
  have inv : incidence relation K * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C,incidence,relation,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ,
        Matrix.of_apply,ne_eq,Fin.ext_iff] <;>
      norm_num [double]
  have le := Matrix.rank_mul_le_left (incidence relation K) C
  rw [inv,Matrix.rank_one,Fintype.card_fin] at le
  exact le_antisymm (by simpa using (incidence relation K).rank_le_card_width) le

assert_kernel_only overlaps
assert_kernel_only count
assert_kernel_only lower
assert_kernel_only rank_two
assert_kernel_only rank_three
end OffDiagonal
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
