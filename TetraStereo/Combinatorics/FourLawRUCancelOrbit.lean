import TetraStereo.Combinatorics.FourLawRUCancelEven
import TetraStereo.Combinatorics.FourLawRUCancelDominance

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}


theorem triple_units (n : ℕ) (hn : n ≠ 0) :
    ∃ a b t : ℕ, a.Coprime n ∧ b.Coprime n ∧ t.Coprime n ∧
      a + 2*t ≡ 3 [MOD n] ∧ 3 + 2*t ≡ b [MOD n] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,1,1,by simp,by simp,by simp,Nat.modEq_one,Nat.modEq_one⟩
  | prime_pow p k hp hk =>
    by_cases h : p ∣ 5
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
      subst p
      have e : 1 ≤ 5^k := Nat.one_le_iff_ne_zero.mpr hn
      refine ⟨5^k-1,7,2,((Nat.coprime_self_sub_right e).mpr (by simp)).symm,
        hp.coprime_pow_of_not_dvd (by decide),hp.coprime_pow_of_not_dvd (by decide),?_,by rfl⟩
      rw [show 5^k-1+2*2=3+5^k by omega]
      simp [Nat.ModEq]
    exact ⟨1,5,1,by simp,hp.coprime_pow_of_not_dvd h,by simp,by rfl,by rfl⟩
  | coprime a b ha hb co ia ib =>
    obtain ⟨u,v,t,hu,hv,ht,h,j⟩ := ia (by omega)
    obtain ⟨w,z,y,hw,hz,hy,k,l⟩ := ib (by omega)
    obtain ⟨r,ru,rw'⟩ := Nat.chineseRemainder co u w
    obtain ⟨s,sv,sz⟩ := Nat.chineseRemainder co v z
    obtain ⟨d,dt,dy⟩ := Nat.chineseRemainder co t y
    exact ⟨r,s,d,Nat.coprime_mul_iff_right.mpr ⟨ru.gcd_eq.trans hu,rw'.gcd_eq.trans hw⟩,
      Nat.coprime_mul_iff_right.mpr ⟨sv.gcd_eq.trans hv,sz.gcd_eq.trans hz⟩,
      Nat.coprime_mul_iff_right.mpr ⟨dt.gcd_eq.trans ht,dy.gcd_eq.trans hy⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(ru.add (dt.mul_left 2)).trans h,(rw'.add (dy.mul_left 2)).trans k⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨((dt.mul_left 2).add_left 3).trans (j.trans sv.symm),
        ((dy.mul_left 2).add_left 3).trans (l.trans sz.symm)⟩⟩

/-- It suffices to produce a strict excess relation along the unit orbit. -/
theorem orbit_torsion (hx : Rational x) (eq : Deck 3 x y) {i : I}
    (ns : coeff x s i ≠ 0) (hm : 0 < m) (kill : m • s = 0)
    {n a b : ℕ} (hn : 2 < n) (ha : a.Coprime m) (hb : b.Coprime m)
    (step : ∀ u : ℕ, u.Coprime m → ratio x y (u • s) i ^ n =
      ratio x y (a • u • s) i * ratio x y (b • u • s) i) :
    ∃ k : ℕ, 0 < k ∧ ratio x y s i ^ k = 1 := by
  let J := {w : AddChar G ℂ // ∃ u : ℕ, u.Coprime m ∧ w = u • s}
  let act (d : ℕ) (hd : d.Coprime m) (w : J) : J := ⟨d • w.val,by
    obtain ⟨u,hu,hu'⟩ := w.property
    exact ⟨d*u,hd.mul_left hu,by rw [hu',mul_smul]⟩⟩
  have ne (w : J) : ratio x y w.val i ≠ 0 := by
    obtain ⟨u,hu,hu'⟩ := w.property
    have live := survives hx hm kill ns hu
    rw [hu']
    apply div_ne_zero _ live
    intro z
    have h := pair_identity eq (by decide) (u • s) i
    rw [z,zero_mul] at h
    exact mul_ne_zero live (hx.neg _ _ live) h
  let R (w : J) := Additive.ofMul (Units.mk0 _ (ne w))
  have rel (w : J) : n • R w = R (act a ha w) + R (act b hb w) := by
    apply Additive.toMul.injective
    apply Units.ext
    change ratio x y w.val i ^ n = ratio x y (a • w.val) i * ratio x y (b • w.val) i
    obtain ⟨u,hu,hu'⟩ := w.property
    rw [hu']
    exact step u hu
  let w : J := ⟨s,1,by simp,by simp⟩
  obtain ⟨k,hk,h⟩ := excess_torsion R (act a ha) (act b hb) hn rel w
  refine ⟨k,hk,?_⟩
  have v := congrArg Additive.toMul h
  exact congrArg Units.val v

assert_kernel_only orbit_torsion
end
end TetraStereo.Four.Law.Spectral.Binary
