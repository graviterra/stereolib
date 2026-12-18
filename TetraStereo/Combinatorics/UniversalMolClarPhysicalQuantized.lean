import TetraStereo.Combinatorics.UniversalMolClarPhysicalQuartet
import TetraStereo.Combinatorics.UniversalMolClarLoopStarQuantized

/-! # All-or-nothing contrast for arbitrary symmetric Pauli words

A word detects the two pure standards precisely when its coefficient
is constant on their common unshifted support and separates the
two supports obtained by applying its flip pattern. Every detection
attains twice the overlap in absolute value.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Q R S : Drawing E}
  {w : Quantum.Word (Sites I)}

def Sensitive (P Q R S : Drawing E) (w : Quantum.Word (Sites I)) :=
  Star.TrivialChar P.val Q.val w ∧
  ∃ x y, Star.accepts P.val x ∧ Star.accepts Q.val (flipWord w x) ∧
    Star.accepts R.val y ∧ Star.accepts S.val (flipWord w y) ∧ coeff w x ≠ coeff w y

theorem collision.trivial (f : collision P Q R S) (h : Star.TrivialChar P.val Q.val w) :
    Star.TrivialChar R.val S.val w := by
  intro x p q
  have m := (f.flat_eq (Bonds.flipped x)).mpr ⟨p,q⟩
  exact h x m.1 m.2

theorem even_symmetric (h : Even (occurs Y w)) (x y) : matrix w x y = matrix w y x := by
  rw [←hermitian,matrix_conj,h.neg_one_pow,one_mul]

variable [DecidableEq I]

theorem collision.quantized (f : collision P Q R S) (h : ∀ x y, matrix w x y = matrix w y x) :
    ‖Physical.contrast (ray P Q R S) (ray R S P Q) (matrix w)‖ =
      if Sensitive P Q R S w then 2 * Star.overlap P.val Q.val else 0 := by
  have g : collision R S P Q := Eq.symm f
  rw [ray,ray,transition _ _ _ _ _ h]
  by_cases c : Star.TrivialChar P.val Q.val w
  · by_cases k : Star.Connected P.val Q.val w
    · have o := (f.connected w).mp k
      split
      next pos =>
        obtain ⟨_,x,y,p,q,r,s,n⟩ := pos
        rw [c.transition p q,(f.trivial c).transition r s,←f.bare,←mul_sub,
          (Star.coeff_pm w x y).resolve_left n,
          show -coeff w y - coeff w y = -2 * coeff w y by ring,
          norm_mul,k.bare_norm,norm_mul,norm_neg,Complex.norm_ofNat,Star.coeff_norm,mul_one,mul_comm]
      next neg =>
        obtain ⟨x,p,q⟩ := k
        obtain ⟨y,r,s⟩ := o
        have e : coeff w x = coeff w y := by_contra fun n => neg ⟨c,x,y,p,q,r,s,n⟩
        rw [c.transition p q,(f.trivial c).transition r s,f.bare,e,sub_self,norm_zero]
    have n : ¬Sensitive P Q R S w := by
      rintro ⟨_,x,_,p,q,_⟩
      exact k ⟨x,p,q⟩
    rw [if_neg n,Star.no_transition k,Star.no_transition (mt (f.connected w).mpr k),sub_self,norm_zero]
  rw [if_neg (show ¬Sensitive P Q R S w from fun t => c t.1),Star.character_zero c,
    Star.character_zero (mt g.trivial c),sub_self,norm_zero]

theorem collision.quartet (f : collision P Q R S)
    {T : Finset (Sites I)} (k : T.card = 4) (a z : Bits I) :
    ‖Physical.contrast (ray P Q R S) (ray R S P Q) (marginal T a z)‖ =
      if Sensitive P Q R S (masked T a) then Star.overlap P.val Q.val / 8 else 0 := by
  rw [four_norm (A := ray P Q R S) (B := ray R S P Q) (drawn_state ..) (drawn_state ..) f.same k,
    f.quantized (xz_symmetric (masked_real T a))]
  split <;> ring

assert_kernel_only even_symmetric
assert_kernel_only collision.quantized
assert_kernel_only collision.quartet
end
end TetraStereo.Clar.Physical
