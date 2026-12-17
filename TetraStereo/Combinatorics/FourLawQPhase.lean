import TetraStereo.Combinatorics.FourLawQDoubled

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Mirror
variable {N : ℕ} [Fact p.Prime] {x y : ZMod p → Unit → ℂ} {s : AddChar (ZMod p) ℂ}

theorem parameter (hs : s ≠ 0) (t : AddChar (ZMod p) ℂ) (ht : t ≠ 0) :
    ∃ u : ℕ, u.Coprime p ∧ u • s = t := by
  let e : ZMod p ≃+ AddChar (ZMod p) ℂ := AddChar.zmodAddEquiv
  have a : e.symm s ≠ 0 := by simpa
  have b : e.symm t ≠ 0 := by simpa
  let v := e.symm t / e.symm s
  refine ⟨v.val,?_,?_⟩
  · rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr (div_ne_zero b a)
  apply e.symm.injective
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
  exact div_mul_cancel₀ _ a

theorem hit_root (hs : s ≠ 0) {r : ℂ} (e : r^p = 1) : ∃ a, s a = r := by
  obtain ⟨g,hg⟩ : ∃ g, s g ≠ 1 := by
    by_contra! h
    exact hs (by ext a;exact h a)
  have dv : orderOf (s g) ∣ p := by
    rw [orderOf_dvd_iff_pow_eq_one,← s.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,
      zero_mul,s.map_zero_eq_one]
  have pr : IsPrimitiveRoot (s g) p := IsPrimitiveRoot.iff_orderOf.mpr
    (((Fact.out : p.Prime).eq_one_or_self_of_dvd _ dv).resolve_left (fun a => hg (orderOf_eq_one_iff.mp a)))
  obtain ⟨i,_,hi⟩ := pr.eq_pow_of_pow_eq_one e
  exact ⟨i • g,(s.map_nsmul_eq_pow i g).trans hi⟩

open Polynomial

theorem from_phase (hx : Rational x) (hy : Rational y)
    (same : coeff x 0 () = coeff y 0 ()) (hs : s ≠ 0)
    {r : ℂ} (hr : r^p = 1) (e : coeff y s () = r * coeff x s ()) :
    ∃ a, y = fun u => x (a+u) := by
  obtain ⟨a,rfl⟩ := hit_root hs hr
  apply translate (AddChar.doubleDualEmb a)
  rintro t ⟨⟩
  change coeff y t () = t a * coeff x t ()
  by_cases ht : t = 0
  · subst t;simp [same]
  obtain ⟨u,hu,rfl⟩ := parameter hs t ht
  have pos := (Fact.out : p.Prime).pos
  obtain ⟨ζ,hζ⟩ : ∃ z : ℂ, IsPrimitiveRoot z p :=
    ⟨_,Complex.isPrimitiveRoot_exp p pos.ne'⟩
  obtain ⟨P,hP⟩ := as_poly pos (dvd_refl p) hζ hx s
  obtain ⟨Q,hQ⟩ := as_poly pos (dvd_refl p) hζ hy s
  obtain ⟨j,_,hj⟩ := hζ.eq_pow_of_pow_eq_one hr
  have eq := transfer (P := Q) (Q := X^j*P) pos hζ (by
    rw [← pow_one ζ,hQ,map_mul,map_pow,aeval_X,hP,one_smul,pow_one,hj];exact e) hu
  rw [hQ,map_mul,map_pow,aeval_X,hP,pow_right_comm,hj] at eq
  exact eq

assert_kernel_only from_phase

end Mirror
end Spectral

end Law

end
end TetraStereo.Four
