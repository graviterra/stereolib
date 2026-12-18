import TetraStereo.Combinatorics.UniversalMolClarSixCurveList

/-! # Exactly 2n−3 fixed supplementary probabilities when n−1 is a power of two
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Menu Inertia Quantum
variable {J H : Type*} [Fintype J] [Fintype H]
  {F : (J → ℂ) →ₗ[ℂ] Vector H} {k d n : ℕ}

theorem local_upper (i : Function.Injective F) (q : Fintype.card J = n) (m : 2 ≤ n) :
    LocalSupplement F (2*n-3) := by
  obtain ⟨R,_,r⟩ := phase_retrieval i ((Module.finrank_pi ℂ).trans q) m
  refine ⟨fun j => basis R (extra j),fun _ => basis_local _ _,fun _ => basis_orthogonal _ _,?_⟩
  intro x y _ _ b e
  have a (j : Fin (2*n-1)) :
      probability R (base j) (F x) = probability R (base j) (F y) :=
    b _ (basis_real R (point j) (fun _ => false))
  have t (j : Fin (2*n-3)) :
      probability R (extra j) (F x) = probability R (extra j) (F y) := by
    have w := e j
    rw [product_score,product_score] at w
    exact w
  obtain ⟨c,v,l⟩ := r x y a t
  rw [l,map_smul,Support.phase_gram _ v]

theorem LocalSupplement.lower (h : LocalSupplement F k)
    (b : RealBasis F) (i : Function.Injective F)
    (u : 2^d < Fintype.card J) (v : Fintype.card J ≤ 2^(d+1)) :
    Fintype.card J + 2^d - 2 ≤ k := by
  have l := h.scalar.lower b i u v
  by_contra! m
  obtain ⟨B,_,_,t⟩ := h
  obtain ⟨p,q,a,w,r,e,g,f⟩ := power_parameters u v
  let A (j : Fin k) (s : Word H) := ∏ y, B j (fun _ => false) y (s y)
  have z : Fintype.card (Fin k) + Fintype.card Empty <
      p + q + toll (Fintype.card J) p (Fintype.card (Fin k)) := by
    rw [Fintype.card_fin,Fintype.card_eq_zero,add_zero,toll,min_eq_right (f.trans (e.symm ▸ l)),
      e,g,pow_succ]
    omega
  obtain ⟨x,y,s,o,_⟩ := combined (underlying_inj b i) A (fun _ : Empty => 0) a w r z
  have j := t (wave x y) (wave x (-y))
  rw [real_wave b,real_wave b,map_neg] at j
  refine s.different (j s.left s.right (real_agree s) ?_)
  intro y
  simp only [product_readout,readout_score]
  exact o y

theorem exact_supplement (b : RealBasis F) (i : Function.Injective F)
    (h : Fintype.card J = 2^d+1) :
    IsLeast {k | Supplement F k} (2*Fintype.card J-3) ∧
    IsLeast {k | LocalSupplement F k} (2*Fintype.card J-3) := by
  have p : 0 < 2^d := pow_pos (by decide) _
  have v : Fintype.card J ≤ 2^(d+1) := by rw [pow_succ]; omega
  have l := local_upper i rfl (by omega)
  have g (k) (t : Supplement F k) : 2*Fintype.card J-3 ≤ k := by
    have z := t.lower b i (by omega) v
    rw [pow_succ] at z
    omega
  exact ⟨⟨l.scalar,fun k => g k⟩,⟨l,fun k a => g k (LocalSupplement.scalar a)⟩⟩

assert_kernel_only local_upper
assert_kernel_only LocalSupplement.lower
assert_kernel_only exact_supplement
end
end TetraStereo.Clar.Six.Curve
