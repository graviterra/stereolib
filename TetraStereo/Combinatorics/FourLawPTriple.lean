import TetraStereo.Combinatorics.FourLawFScale

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

/-- In prime order a single nonzero supported frequency gives radius one.
The zero frequency always has the empty representation. -/
theorem prime_radius [Fact p.Prime] {I : Type} {x : ZMod p → I → ℂ}
    (hx : Rational x) (s : AddChar (ZMod p) ℂ) (hs : s ≠ 0)
    (i : I) (hi : coeff x s i ≠ 0) : Radius x 1 := by
  intro t
  by_cases ht : t = 0
  · exact ⟨[],by simp,by simp [modes,ht],by simp [spectrum]⟩
  let e : ZMod p ≃+ AddChar (ZMod p) ℂ := AddChar.zmodAddEquiv
  have a : e.symm s ≠ 0 := by simpa
  have b : e.symm t ≠ 0 := by simpa
  let v := e.symm t / e.symm s
  have hv : v ≠ 0 := div_ne_zero b a
  have co : v.val.Coprime (Fintype.card (ZMod p)) := by
    rw [ZMod.card,← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hv
  have nz := hx.unit s i co hi
  have eq : v.val • s = t := by
    apply e.symm.injective
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ a
  rw [eq] at nz
  exact ⟨[(t,i)],by simp,by simp [modes],by simpa [spectrum]⟩

theorem pair_identity {G I : Type} [AddCommGroup G] [Fintype G] {x y : G → I → ℂ}
    {k : ℕ} (eq : Deck k x y) (hk : 2 ≤ k) (s : AddChar G ℂ) (i : I) :
    coeff x s i * coeff x (-s) i = coeff y s i * coeff y (-s) i := by
  simpa [spectrum] using eq.relation [(s,i),(-s,i)] (by simpa using hk) (by simp [modes])

theorem prime_three [Fact p.Prime] {I : Type} {x y : ZMod p → I → ℂ}
    (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y) :
    ∃ a : ZMod p, y = fun u => x (a+u) := by
  classical
  by_cases h : ∃ s : AddChar (ZMod p) ℂ, s ≠ 0 ∧ ∃ i, coeff x s i ≠ 0
  · obtain ⟨s,hs,i,hi⟩ := h
    exact (prime_radius hx s hs i hi).reconstruct eq
  push Not at h
  have same : x = y := by
    apply separate
    intro s i
    by_cases hs : s = 0
    · subst s
      simpa [spectrum] using eq.relation [(0,i)] (by simp) (by simp [modes])
    rw [h s hs i]
    by_contra hn
    have e := pair_identity eq (by decide) s i
    rw [h s hs i,zero_mul] at e
    exact (mul_ne_zero (Ne.symm hn) (hy.neg s i (Ne.symm hn))) e.symm
  exact ⟨0,by simp [same]⟩

theorem prime_inner (p : ℕ) [Fact p.Prime] : TranslationBound p 3 := by
  intro x y h
  have eq : Deck 3 (signs y) (signs x) := by
    intro L hl
    change ∑ a, shiftedProd (signs y) L a = ∑ a, shiftedProd (signs x) L a
    rw [signs_sum,signs_sum,h _ (by rwa [List.length_map])]
  obtain ⟨a,ha⟩ := prime_three (signs_rat y) (signs_rat x) eq
  refine ⟨a,?_⟩
  funext j
  apply signs_inj
  have e := congrFun (congrFun ha j) ()
  simpa only [signs,step,Units.val_one,mul_one] using e

assert_kernel_only prime_three
assert_kernel_only prime_inner

end Spectral

end Law

end
end TetraStereo.Four
