import TetraStereo.Combinatorics.UniversalMolClarSixRankLocal

/-! # A real polynomial section already separates all conjugate rays
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame Polynomial Bethe
variable {m : ℕ} {S : Finset ℂ} {P Q : ℂ[X]}

theorem mirror (r : RealSection m S) (u : P.natDegree ≤ m) (g : Q = mate P)
    (h : Agree P Q S) : ∃ c : ℂ, Complex.normSq c = 1 ∧ P = C c * Q := by
  have e : Curve.axis P = Curve.axis Q := by rw [g,Curve.axis,Curve.axis,mate_twice,mul_comm]
  by_cases t : Q = 0
  · rw [t] at e ⊢
    exact ⟨1,map_one _,by rw [axis_zero e,mul_zero]⟩
  have w : mate P = C 1 * Q := by rw [g,map_one,one_mul]
  have v : ¬Free P Q := by
    rintro ⟨i,j,d⟩
    refine r (cosine P) (sine P) ((cosine_degree P).trans u) ((sine_degree P).trans u)
      (cosine_real P) (sine_real P) ⟨i,j,?_⟩ ?_
    · rw [minor_mirror w]
      simp [d]
    intro z a
    rw [secant_mirror w,secant_zero e (h z a),mul_zero]
  obtain ⟨c,k⟩ := proportional_left v t
  obtain ⟨x,p⟩ := vertical t
  have b := common_axis e x
  rw [k,eval_mul,eval_C,map_mul] at b
  exact ⟨c,mul_right_cancel₀ (Complex.normSq_eq_zero.not.mpr (p _ rfl))
    (b.trans (one_mul _).symm),k⟩

variable {I H : Type*} [Fintype I] [Fintype H] {F : (I → ℂ) →ₗ[ℂ] Curve.Vector H}
  {R : H → Dial} {k : ℕ}

theorem section_menu (a : RealBasis F) (i : Function.Injective F)
    (r : RealSection m S) (d : Fintype.card I = m+1) (u : S.card = k) :
    ConjugateMenu F k := by
  obtain ⟨R,h⟩ := Bethe.fits i d (Nat.succ_pos _)
  let j := Fintype.equivFinOfCardEq (show Fintype.card S = k from (Fintype.card_coe _).trans u)
  refine ⟨fun t => settings R (j.symm t).val,?_⟩
  intro x y b w
  obtain ⟨P,p,v⟩ := h.low x
  obtain ⟨Q,_,s⟩ := h.low y
  have c : y = flip x := i (by rw [code_flip a];exact (funext b.conjugate).symm)
  have g : Q = mate P := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨z,rfl⟩
    change Polynomial.eval _ _ = Polynomial.eval _ _
    rw [mate_eval,Complex.conj_ofReal,v,s,c]
    exact (scan_star a _ _).symm
  have t : Agree P Q S := by
    intro z l
    have e := w (j ⟨z,l⟩)
    simp only [Equiv.symm_apply_apply] at e
    rw [v,s]
    exact e
  obtain ⟨z,e,f⟩ := mirror r (Nat.le_of_lt_succ p) g t
  apply b.different
  have l : x = z • y := by
    apply h.reads.injective
    funext t
    change scan R F x t = scan R F (z • y) t
    rw [map_smul,Pi.smul_apply,←v,←s,f,eval_mul,eval_C]
    rfl
  exact (show Phase x y from ⟨z,e,l⟩).gram_eq F

assert_kernel_only section_menu
end
end TetraStereo.Clar.Six.Rank
