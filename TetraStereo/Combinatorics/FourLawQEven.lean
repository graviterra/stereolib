import TetraStereo.Combinatorics.FourLawQShared

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Select
variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

theorem two_views [Fact p.Prime] (x : ZMod p → Bool) (a : Steps p) (i : Channel p 3) :
    ∑ s : AddChar (Steps p) ℂ, (1 + s (rev p)) * s (-a) * coeff (light 3 x) s i =
      Fintype.card (Steps p) * (Mirror.row x a.toMul i.val : ℂ) := by
  have h : (a + rev p).toMul = -a.toMul := mul_neg_one _
  have r : -(rev p) = rev p := by
    apply neg_eq_of_add_eq_zero_right
    change Additive.ofMul ((-1 : Dir p)*(-1)) = Additive.ofMul 1
    rw [neg_one_mul,neg_neg]
  have e : (Mirror.row x a.toMul i.val : ℂ) = light 3 x a i + light 3 x (a+rev p) i := by
    unfold Mirror.row light
    rw [Complex.ofReal_add,h]
    rfl
  rw [e,mul_add,← inversion,← inversion,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [neg_add_rev,r,s.map_add_eq_mul,add_mul,one_mul,add_mul]

theorem from_even [Fact p.Prime] {v w : ZMod p → Bool} (hp : Odd p)
    (b : Steps p) (e : ∀ s : AddChar (Steps p) ℂ, s (rev p) = 1 → ∀ i,
      coeff (light 3 v) s i = s (-b) * coeff (light 3 w) s i) :
    v ∈ views w := by
  refine Mirror.one_row hp (a := (0 : Steps p).toMul) (b := b.toMul) fun L hl => ?_
  let i : Channel p 3 := ⟨L,hl⟩
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card (Steps p) : ℂ) ≠ 0)
  rw [← two_views v 0 i,← two_views w b i]
  refine sum_congr rfl fun s _ => ?_
  rcases reversal s with h|h
  · rw [e s h,neg_zero,s.map_zero_eq_one,mul_one,mul_assoc]
  rw [h,add_neg_cancel,zero_mul,zero_mul,zero_mul,zero_mul]

theorem from_view (t : Tie6 x y) (v : x ∈ views y) :
    ∃ b : Steps n, ∀ s : AddChar (Steps n) ℂ, ∀ i, coeff (light 3 x) s i =
      s (-b) * coeff (light 3 y) s i := by
  obtain ⟨a,d,h|h⟩ := has_view.mp v
  · let b := Additive.ofMul d
    refine ⟨b,fun s i => ?_⟩
    rw [← coeff_translate (light 3 y) s i b]
    refine sum_congr rfl fun u _ => congrArg (fun z => s u * z) ?_
    have g := (at_offsets i.val i.property).move u.toMul a d y
    rw [h,add_comm]
    exact congrArg Complex.ofReal g
  have e := t.same
  rw [h,wt_flip,wt_step] at e
  exact False.elim (t.ub (by rw [wt_flip,t.same,e]))

assert_kernel_only from_even
assert_kernel_only from_view

end Select
end Spectral

end Law

end
end TetraStereo.Four
