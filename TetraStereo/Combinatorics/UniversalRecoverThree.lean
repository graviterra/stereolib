import TetraStereo.Combinatorics.UniversalRecoverRoute
import Mathlib.Tactic.Ring

/-! # The complete pooled record determines every color-blind affine triple sum -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic
open Finset
variable {n : ℕ} [NeZero n] {w v : ZMod n → Bool}

namespace AffineTest

/-- Reversing the two colors does not change the score of a sample. -/
def Blind (f : Bool → Bool → Bool → ℤ) :=
  ∀ a b c, f (!a) (!b) (!c) = f a b c

/-- The same uniform start and step are used at each of the three offsets.
Zero and noninvertible steps are included. -/
def triple (w : ZMod n → Bool) (f : Bool → Bool → Bool → ℤ) (r s t : ZMod n) :=
  ∑ d, ∑ a, f (w (a+r*d)) (w (a+s*d)) (w (a+t*d))

private def diff (a b : Bool) : ℤ := if a ≠ b then 1 else 0

private theorem pair (w : ZMod n → Bool) (r s : ZMod n) :
    (∑ d, ∑ a, diff (w (a+r*d)) (w (a+s*d))) = (spread w (s-r).val : ℤ) := by
  unfold spread
  push_cast
  apply sum_congr rfl
  intro d _
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (r*d))]
  simp only [Equiv.coe_addRight,ZMod.natCast_zmod_val]
  have eq (a : ZMod n) : a+r*d+(s-r)*d = a+s*d := by ring
  simp only [eq,diff]

/-- On binary triples the constant and three pair disagreements span the
color-blind scores over the rationals. Doubling avoids halves. -/
private theorem decompose {f : Bool → Bool → Bool → ℤ} (h : Blind f) :
    ∃ A B C D : ℤ, ∀ a b c, 2*f a b c =
      A + B*diff a b + C*diff a c + D*diff b c := by
  let x := f false false false
  let y := f true false false
  let z := f false true false
  let t := f false false true
  refine ⟨2*x, y+z-t-x, y+t-z-x, z+t-y-x, ?_⟩
  have a := h false false false
  have b := h true false false
  have c := h false true false
  have d := h false false true
  simp only [Bool.not_true,Bool.not_false] at a b c d
  intro i j k
  cases i <;> cases j <;> cases k <;> simp [x,y,z,t,diff,a,b,c,d] <;> ring

theorem three_iff :
    traffic w = traffic v ↔
      ∀ f, Blind f → ∀ r s t, triple w f r s t = triple v f r s t := by
  rw [traffic_iff]
  constructor
  · intro h f hf r s t
    obtain ⟨A,B,C,D,E⟩ := decompose hf
    have expand (u : ZMod n → Bool) : 2 * triple u f r s t =
        (∑ _ : ZMod n, ∑ _ : ZMod n, A) +
        B * spread u (s-r).val + C * spread u (t-r).val + D * spread u (t-s).val := by
      unfold triple
      simp only [mul_sum,E,sum_add_distrib]
      simp only [← mul_sum, pair]
    have e := expand w
    rw [h, ← expand v] at e
    omega
  intro h
  funext t
  let f : Bool → Bool → Bool → ℤ := fun a b _ => diff a b
  have blind : Blind f := by
    intro a b c
    cases a <;> cases b <;> rfl
  have eq := h f blind 0 t 0
  simp only [triple,f,zero_mul,add_zero,diff] at eq
  unfold spread
  exact_mod_cast eq

end AffineTest

assert_kernel_only AffineTest.three_iff
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
