import TetraStereo.Combinatorics.ContactWalsh
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Exact real rank of binary translation matrices

An entry is a weight assigned to the XOR of its row and column labels.
Translation by a fixed word multiplies each Walsh character by a sign.
The resulting diagonalization counts the nonzero coefficients, including
for indicator functions that constrain Hamming distance.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Walsh
open ContactWalsh Finset Matrix
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I]

def translate (f : Cube I → ℝ) : Matrix (Cube I) (Cube I) ℝ :=
  Matrix.of fun x y => f (x+y)

/-- Counting-measure Walsh coefficients. -/
def spectrum (f : Cube I → ℝ) (a : Cube I) : ℝ := ∑ x, char a x * f x

def transform (I : Type*) [Fintype I] : Matrix (Cube I) (Cube I) ℝ :=
  Matrix.of char

theorem transform_unit (I : Type*) [Fintype I] : IsUnit (transform I).det := by
  let B : Matrix (Cube I) (Cube I) ℝ :=
    Matrix.of fun x b => char b x * (Fintype.card (Cube I) : ℝ)⁻¹
  have nz : (Fintype.card (Cube I) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  suffices transform I * B = 1 from Matrix.isUnit_det_of_right_inverse this
  ext a b
  simp only [Matrix.mul_apply,transform,B,Matrix.of_apply,← mul_assoc,← sum_mul,
    orthogonality,Matrix.one_apply]
  split
  · exact mul_inv_cancel₀ nz
  exact zero_mul _

theorem diagonalize (f : Cube I → ℝ) :
    transform I * translate f = diagonal (spectrum f) * transform I := by
  ext a y
  rw [Matrix.mul_apply,Matrix.diagonal_mul]
  simp only [transform,translate,Matrix.of_apply,spectrum,sum_mul]
  have sym (u v : Cube I) : char u v = char v u := by simp only [char,mul_comm]
  have twice : y+y = 0 := by
    funext i
    exact (show ∀ z : ZMod 2, z+z = 0 by decide) _
  have shift (x : Cube I) : char a (x+y) * char a y = char a x := by
    rw [sym a (x+y),sym a y,char_mul,add_assoc,twice,add_zero,sym]
  apply Fintype.sum_equiv (Equiv.addRight y)
  intro x
  change char a x * f (x+y) = char a (x+y) * f (x+y) * char a y
  rw [mul_right_comm,shift]

theorem rank_translate (f : Cube I → ℝ) :
    (translate f).rank = Fintype.card {a // spectrum f a ≠ 0} := by
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det _ _ (transform_unit I),diagonalize,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (transform_unit I),Matrix.rank_diagonal]

theorem rank_coeff (f : Cube I → ℝ) :
    (translate f).rank = Fintype.card {a // coeff a f ≠ 0} := by
  have nz : (Fintype.card (Cube I) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [rank_translate,Fintype.card_subtype,Fintype.card_subtype]
  simp only [coeff_apply,spectrum,ne_eq,mul_eq_zero,inv_eq_zero,nz,false_or]

def mask (I : Type*) [Fintype I] : Cube I ≃ Finset I where
  toFun x := univ.filter (fun i => x i ≠ 0)
  invFun s i := if i ∈ s then 1 else 0
  left_inv x := by
    funext i
    have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases bit (x i) with h|h <;> simp [h]
  right_inv s := by
    ext i
    by_cases h : i ∈ s <;> simp [h]

def ball (r : ℕ) (x : Cube I) : ℝ := if (mask I x).card ≤ r then 1 else 0

theorem ball_entry (r : ℕ) (x y : Cube I) :
    translate (ball r) x y = if (univ.filter fun i => x i ≠ y i).card ≤ r then 1 else 0 := by
  have bits : ∀ a b : ZMod 2, a+b ≠ 0 ↔ a ≠ b := by decide
  simp only [translate,Matrix.of_apply,ball,mask,Equiv.coe_fn_mk,Pi.add_apply,bits]

theorem layer_card (I : Type*) [Fintype I] (k : ℕ) :
    Fintype.card {x : Cube I // (mask I x).card = k} = (Fintype.card I).choose k := by
  let e : {x : Cube I // (mask I x).card = k} ≃ ↥(univ.powersetCard k : Finset (Finset I)) :=
    (mask I).subtypeEquiv fun x => by simp
  rw [Fintype.card_congr e,Fintype.card_coe,card_powersetCard,card_univ]

private theorem small_masks (I : Type*) [Fintype I] :
    univ.filter (fun x : Cube I => (mask I x).card ≤ 1) =
      insert ((mask I).symm ∅) (univ.image (fun i : I => (mask I).symm {i})) := by
  ext x
  have fwd (s : Finset I) : x = (mask I).symm s ↔ mask I x = s := by
    rw [Equiv.eq_symm_apply]
  have rev (s : Finset I) : (mask I).symm s = x ↔ mask I x = s := by
    rw [eq_comm,fwd]
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_image,fwd,rev]
  have small : (mask I x).card ≤ 1 ↔ (mask I x).card = 0 ∨ (mask I x).card = 1 := by omega
  rw [small,card_eq_zero,card_eq_one]

theorem spectrum_ball_one (a : Cube I) :
    spectrum (ball 1) a = 1+(Fintype.card I : ℝ)-2*(mask I a).card := by
  have base : char a ((mask I).symm ∅) = 1 := by simp [char,mask,phase]
  have sgn (i : I) : char a ((mask I).symm {i}) =
      1-2*(if a i ≠ 0 then (1:ℝ) else 0) := by
    simp [char,mask,mul_ite,phase]
    split <;> ring
  have inj : Set.InjOn (fun i : I => (mask I).symm {i}) (univ : Finset I) :=
    fun _ _ _ _ h => singleton_injective ((mask I).symm.injective h)
  have disjoint : (mask I).symm ∅ ∉ univ.image (fun i : I => (mask I).symm {i}) := by
    simp
  simp only [spectrum,ball,mul_ite,mul_one,mul_zero,← sum_filter,small_masks,
    sum_insert disjoint,base,sum_image inj,sgn,sum_sub_distrib]
  simp [mask]
  ring

theorem zero_ball_one (a : Cube I) :
    spectrum (ball 1) a = 0 ↔ 2*(mask I a).card = Fintype.card I+1 := by
  rw [spectrum_ball_one,sub_eq_zero,eq_comm,add_comm (1:ℝ)]
  norm_cast

/-- Odd cube dimensions lose exactly one Hamming layer. Even dimensions
give an invertible matrix. -/
private theorem rank_ball_core (I : Type*) [Fintype I] :
    (translate (ball (I := I) 1)).rank =
      2^(Fintype.card I) - (if Fintype.card I % 2 = 1 then
        (Fintype.card I).choose ((Fintype.card I+1)/2) else 0) := by
  rw [rank_translate,Fintype.card_subtype_compl,Fintype.card_congr (mask I),Fintype.card_finset]
  congr 1
  split
  · rename_i odd
    rw [← layer_card,Fintype.card_subtype,Fintype.card_subtype]
    apply congrArg Finset.card
    ext a
    simp only [mem_filter,mem_univ,true_and,zero_ball_one]
    omega
  rename_i even
  rw [Fintype.card_subtype,card_eq_zero]
  ext a
  simp only [mem_filter,mem_univ,true_and,zero_ball_one,notMem_empty,iff_false]
  omega

theorem rank_ball_one (I : Type*) [Fintype I] [Fintype (Cube I)] :
    (translate (ball (I := I) 1)).rank =
      2^(Fintype.card I) - (if Fintype.card I % 2 = 1 then
        (Fintype.card I).choose ((Fintype.card I+1)/2) else 0) := by
  refine Eq.trans ?_ (rank_ball_core I)
  exact congrArg (fun i => @Matrix.rank _ _ _ i _ (translate (ball (I := I) 1)))
    (Subsingleton.elim _ _)

theorem rank_three :
    (translate (ball (I := Fin 3) 1)).rank = 5 := by
  rw [rank_ball_one,Fintype.card_fin]
  decide

assert_kernel_only ball_entry
assert_kernel_only layer_card
assert_kernel_only spectrum_ball_one
assert_kernel_only zero_ball_one
assert_kernel_only rank_ball_one
assert_kernel_only rank_three

assert_kernel_only transform_unit
assert_kernel_only diagonalize
assert_kernel_only rank_translate
assert_kernel_only rank_coeff
end
end TetraStereo.Combinatorics.Universal.Noise.Walsh
