import TetraStereo.Gaussian.TensorDetectionLines
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Graviterra — a signed dependence on any 2n+2 planar slopes

The compressed coordinate vector has length 2n+1. A linear dependence
therefore annihilates every order-n product. The trace on these lines is
one, so the same dependence has total coefficient zero.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open Module
universe v w
variable {I : Type v} [Fintype I] {J : Type w} [Fintype J] {u v : I} {n : ℕ}

theorem trace_zero (p : J → Projection I) (w : J → ℝ)
    (trace : ∀ j, (p j).val u u + (p j).val v v = 1)
    (h : ∀ a b : Fin n → I, ∑ i, w i * ∏ j, (p i).val (a j) (b j) = 0) :
    ∑ i, w i = 0 := by
  induction n with
  | zero => simpa using h Fin.elim0 Fin.elim0
  | succ n ih =>
    apply ih
    intro a b
    have hu := h (Fin.cons u a) (Fin.cons u b)
    have hv := h (Fin.cons v a) (Fin.cons v b)
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] at hu hv
    have eq := congrArg₂ HAdd.hAdd hu hv
    rw [zero_add,← Finset.sum_add_distrib] at eq
    simp_rw [← mul_add,← add_mul,trace,one_mul] at eq
    exact eq

theorem relation [DecidableEq I] (h : u ≠ v) (t : J → ℝ) (large : 2*n+1 < Fintype.card J) :
    ∃ w : J → ℝ, (∃ i, w i ≠ 0) ∧ (∑ i, w i) = 0 ∧
      ∀ a b : Fin n → I, ∑ i, w i * ∏ j, (line h (t i)).val (a j) (b j) = 0 := by
  let F : J → Fin (2*n+1) → ℝ := fun i k => (t i)^k.val / (1+(t i)^2)^n
  have bad : ¬ LinearIndependent ℝ F := by
    intro good
    have small := good.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at small
    exact large.not_ge small
  obtain ⟨w,eq,nz⟩ := Fintype.not_linearIndependent_iff.mp bad
  have annihilate (a b : Fin n → I) :
      ∑ i, w i * ∏ j, (line h (t i)).val (a j) (b j) = 0 := by
    obtain ⟨c,k,hk,e⟩ := line_monomial h a b
    let r : Fin (2*n+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    have z : ∑ i, w i * ((t i)^k / (1+(t i)^2)^n) = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] using congrFun eq r
    simp_rw [e]
    calc
      _ = c * ∑ i, w i * ((t i)^k / (1+(t i)^2)^n) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by rw [z,mul_zero]
  exact ⟨w,nz,trace_zero (fun i => line h (t i)) w
    (fun i => line_trace h (t i)) annihilate,annihilate⟩

end Graviterra.TensorDetection.Law.Projection

#print axioms Graviterra.TensorDetection.Law.Projection.trace_zero
#print axioms Graviterra.TensorDetection.Law.Projection.relation
