import TetraStereo.Combinatorics.UniversalMolClarPhysicalUniversal
import TetraStereo.Combinatorics.UniversalMolClarLoopStarMasks

/-! # The symmetric transition formula for the four-drawing pair

Symmetric product statistics of the pair reduce to a difference of
two singlet transitions. For a word with only X and identity factors,
the transitions coincide by common-axis invariance.
-/
namespace TetraStereo.Clar.Physical
open Finset Equiv Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

theorem sym_sum {H : Type*} [Fintype H] (f : H → H → ℂ)
    (M : Obs H) (s : ∀ x y, M x y = M y x) :
    (∑ x, ∑ y, (f x y + f y x) * M x y) = 2 * ∑ x, ∑ y, f x y * M x y := by
  simp only [add_mul,sum_add_distrib,two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg (_ * ·) (s _ _)

theorem coherent_form {H : Type*} [Fintype H] (v w : H → ℂ)
    (M : Obs H) (s : ∀ x y, M x y = M y x) :
    (∑ x, ∑ y, coherence v w x y * M x y) =
      2 * (form v v M - form w w M) := by
  simp only [coherence,sub_mul,sum_sub_distrib]
  rw [sym_sum (fun x y => conj (v x) * v y) M s,
    sym_sum (fun x y => conj (w x) * w y) M s,mul_sub]
  rfl

theorem xz_symmetric {J : Type*} [Fintype J] {w : Quantum.Word J} (h : ∀ k, w k ≠ Y)
    (x y : Spin J) : matrix w x y = matrix w y x := by
  refine prod_congr rfl fun k _ => ?_
  simp only [Function.comp_apply,pauli]
  have e := h k
  cases u : w k <;> cases x k <;> cases y k <;> simp_all [entry]

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E}

theorem transition (P Q R S : Drawing E) (M : Obs (Bits I)) (s : ∀ x y, M x y = M y x) :
    contrast (vector (state P Q R S)) (vector (state R S P Q)) M =
      form (Bonds.bond P.val) (Bonds.bond Q.val) M - form (Bonds.bond R.val) (Bonds.bond S.val) M := by
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [contrast,read_vector,read_vector,←coherent_form _ _ M s]
  simp only [coherence_eq,mul_comm (Bonds.bond Q.val _) (Bonds.bond P.val _),
    mul_comm (Bonds.bond S.val _) (Bonds.bond R.val _),sub_mul,sum_sub_distrib]
  rw [sym_sum (fun x y => Bonds.bond P.val x * Bonds.bond Q.val y) M s,
    sym_sum (fun x y => Bonds.bond R.val x * Bonds.bond S.val y) M s,mul_sub]
  simp only [form,Star.bond_real]

theorem invariant (P Q R S : Drawing E) : Invariant (vector (state P Q R S)) := by
  intro U hu
  have e (p : Perm I) (x : Bits I) :
      ∑ y, Bonds.bond p y * power (Sites I) U y x = Bonds.bond p x :=
    congrFun (Bonds.rotation p hu) x
  funext x j
  change (∑ y, state P Q R S y * power (Sites I) U y x) = state P Q R S x
  simp only [state,mix,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum,e]

theorem collision.overlap (f : collision P Q R S) :
    Star.overlap P.val Q.val = Star.overlap R.val S.val := by
  apply Complex.ofReal_injective
  rw [←Star.overlap_form,←Star.overlap_form,←sub_eq_zero,
    ←transition _ _ _ _ _ (by intro x y;simp [eye,eq_comm])]
  have g : collision R S P Q := Eq.symm f
  rw [Physical.contrast,f.unit,g.unit,sub_self]

theorem collision.bare (f : collision P Q R S) (w : Quantum.Word (Sites I)) :
    Star.bare P.val Q.val w = Star.bare R.val S.val w := by
  have s : ∀ k, Star.mask w k ≠ Y := by
    intro k
    rcases Star.mask_letters w k with e|e <;> simp [e]
  rw [←Star.mask_eq,←Star.mask_eq,←sub_eq_zero,
    ←transition _ _ _ _ _ (xz_symmetric s),Physical.contrast,sub_eq_zero]
  exact from_same (invariant _ _ _ _) (invariant _ _ _ _) f.same X (Star.mask_letters _)

theorem collision.connected (f : collision P Q R S) (w : Quantum.Word (Sites I)) :
    Star.Connected P.val Q.val w ↔ Star.Connected R.val S.val w := by
  constructor
  · intro p
    by_contra n
    have k := p.bare_norm
    rw [f.bare,Star.bare_zero n,norm_zero] at k
    exact (Star.overlap_pos _ _).ne k
  · intro p
    by_contra n
    have k := p.bare_norm
    rw [←f.bare,Star.bare_zero n,norm_zero] at k
    exact (Star.overlap_pos _ _).ne k

assert_kernel_only transition
assert_kernel_only invariant
assert_kernel_only collision.overlap
assert_kernel_only collision.bare
assert_kernel_only collision.connected
end
end TetraStereo.Clar.Physical
