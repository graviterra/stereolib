import TetraStereo.Combinatorics.UniversalMolClarSixRankConstants

/-! # Dichotomy between conjugate and genuinely mixed factor exchanges
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Frame

variable {I H : Type*} [Fintype H] {F : (I → ℂ) →ₗ[ℂ] Curve.Vector H}
  {x y : I → ℂ} {f g : Curve.Vector H} {B S : Finset ℂ}

def flip (x : I → ℂ) := fun i => conj (x i)

def signals (x y : I → ℂ) : Panel I :=
  fun t => ![x,y,flip y,flip x] t.1 t.2

omit [Fintype H] in
theorem code_flip (a : RealBasis F) (x : I → ℂ) : F (flip x) = flip (F x) := by
  let p : Menu.RVec I := fun i => (x i).re
  let q : Menu.RVec I := fun i => (x i).im
  have e : x = Menu.wave p q := rfl
  rw [e,show flip (Menu.wave p q) = Menu.wave p (-q) from rfl,real_wave a,real_wave a,map_neg]
  rfl

theorem rep_flip (a : RealBasis F) (x : I → ℂ) :
    rep F (flip x) = mate (rep F x) := by
  change tensor H (F (flip x)) = mate (tensor H (F x))
  rw [code_flip a,tensor_conj]
  rfl

theorem axis_equation (r : RealProducts f g) :
    Curve.axis (tensor H f) = Curve.axis (tensor H g) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨x,rfl⟩
  have e := r (kronecker H x) (by intros;simp [kronecker])
  change Polynomial.eval _ _ = Polynomial.eval _ _
  rw [axis_real,axis_real,tensor_eval,tensor_eval]
  exact congrArg Complex.ofReal e

variable [Fintype I]

theorem ambiguity (a : RealBasis F) (i : Function.Injective F) (c : constants F ⊆ S)
    (s : Covers B S) (b : Indep B) (r : RealProducts (F x) (F y))
    (f : Free (rep F x) (rep F y)) (g : Free (rep F x) (rep F (flip y))) :
    ∃ U, Covers U (S ∪ entries (signals x y)) ∧
      4*U.card ≤ 4*B.card + 7*Fintype.card I := by
  have e : rep F x * rep F (flip x) = rep F y * rep F (flip y) := by
    rw [rep_flip a,rep_flip a]
    exact axis_equation r
  exact parameters (x := signals x y) s b (tensor_inj.comp i) (rep_sparse F)
    (stable_rep c) f g e

assert_kernel_only axis_equation
assert_kernel_only ambiguity
end
end TetraStereo.Clar.Six.Rank
