import TetraStereo.Combinatorics.FourLawXCost

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

def Periodic (x : Word p) := ∃ d : ZMod p, d ≠ 0 ∧ d ≠ 1 ∧ rotate x d = x

theorem blind_periodic {a : ZMod p} {z : ℂ}
    (ha : IsPrimitiveRoot a (p-1)) (hz : IsPrimitiveRoot z (p-1))
    (h : Periodic x) : component a z x = 0 := by
  haveI : NeZero (p-1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  obtain ⟨d,hd,ne,r⟩ := h
  obtain ⟨m,_,rfl⟩ := ha.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hd)
  have e := rotation ha hz.pow_eq_one x m
  rw [r] at e
  by_contra no
  exact ne ((ha.pow_eq_one_iff_dvd m).mpr (hz.dvd_of_pow_eq_one m
    (mul_right_cancel₀ no (e.trans (one_mul _).symm))))

def Isolates (x : Word p) :=
  ∃ f : Scalar p, Order raw 2 f ∧ f x ≠ 0 ∧
     (∀ d : ZMod p, d ≠ 0 → d ≠ 1 → f (rotate x d) = 0) ∧
     ∀ y, Periodic y → f y = 0

theorem isolate (hp : Odd p) (h : Good x) : Isolates x := by
  have hn : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  haveI : NeZero (p-1) := ⟨hn.ne'⟩
  obtain ⟨a,ha⟩ := generator p
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (p-1) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ hn.ne'⟩
  choose u v unit0 hu hv eq using all_modes hp ha hz h
  let f := fun w => ∑ j ∈ range (p-1), (splitTerm x a z (u j) (v j) w).re
  have ev (m : ℕ) : f (rotate x (a^m)) =
      (∑ j ∈ range (p-1), ((z^m)⁻¹)^j).re := by
    rw [Complex.re_sum]
    exact sum_congr rfl (fun j _ =>
      congrArg Complex.re (term_value ha hz (hu j) (hv j) (eq j) m))
  refine ⟨f,Order.sum' _ (f := fun j w => (splitTerm x a z (u j) (v j) w).re)
    (fun j => quadratic x a z (u j) (v j)),?_,?_,?_⟩
  · have t := ev 0
    simp only [pow_zero,inv_one,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,
      Complex.natCast_re,show rotate x 1 = x by funext i;simp [rotate]] at t
    rw [t]
    exact_mod_cast hn.ne'
  case refine_3 =>
    intro y hy
    exact sum_eq_zero fun j _ => by
      simp [splitTerm,blind_periodic ha (hz.pow_of_coprime _ (unit0 j)) hy]
  intro d hd ne
  obtain ⟨m,hm,rfl⟩ := ha.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hd)
  have nz : (z^m)⁻¹ ≠ 1 := by
    rw [Ne,inv_eq_one]
    exact fun he => ne ((ha.pow_eq_one_iff_dvd m).mpr (hz.dvd_of_pow_eq_one m he))
  rw [ev,geom_sum_eq nz,inv_pow,pow_right_comm z m,hz.pow_eq_one,one_pow,
    inv_one,sub_self,zero_div,Complex.zero_re]

/-- If the marked origins all give the same orbit of step choices,
the interpolation above is already a full rooted certificate. -/
theorem single (hp : Odd p) (hb : b ∈ blocks x) (g : Good b)
    (orbit : ∀ z ∈ blocks x, ∃ d : ZMod p, d ≠ 0 ∧ rotate b d = z) : Wins x := by
  obtain ⟨f,o,pos,zero,_⟩ := isolate hp g
  refine exact_fit hb o pos ?_
  intro z hz ne
  obtain ⟨d,hd,rfl⟩ := orbit z hz
  exact zero d hd fun e => ne (by subst d;funext i;simp [rotate])

assert_kernel_only isolate
assert_kernel_only single
#print axioms isolate

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
