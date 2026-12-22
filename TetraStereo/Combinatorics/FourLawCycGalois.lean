import TetraStereo.Combinatorics.FourLawCycCRT

/-! The cyclic midpoint and change-of-generator laws for Fourier ratios. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {n : ℕ} {i : I}

open Polynomial in
private theorem change_ratio (hx : Rational x) (hy : Rational y)
    (hn : 0 < n) (kill : n • s = 0) (ns : coeff x s i ≠ 0)
    {u v : ℕ} {r : ℂ} (hu : u.Coprime n) (hv : v.Coprime n) (root : r ^ n = 1)
    (eq : ratio x y (u • s) i = r * ratio x y s i) :
    ratio x y ((u*v) • s) i = r^v * ratio x y (v • s) i := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ : ∃ z : ℂ, IsPrimitiveRoot z n :=
    ⟨_,Complex.isPrimitiveRoot_exp n hn.ne'⟩
  obtain ⟨j,_,hj⟩ := hζ.eq_pow_of_pow_eq_one root
  have du : n • u • s = 0 := by rw [smul_comm,kill,nsmul_zero]
  obtain ⟨P,hP⟩ := represent hn kill hζ hx i
  obtain ⟨Q,hQ⟩ := represent hn kill hζ hy i
  obtain ⟨T,hT⟩ := represent hn du hζ hx i
  obtain ⟨R,hR⟩ := represent hn du hζ hy i
  have h := survives hx hn kill ns hu
  rw [ratio,ratio,← mul_div_assoc,div_eq_div_iff h ns] at eq
  have he := Mirror.transfer (P := R*P) (Q := X^j*Q*T) hn hζ (by
    rw [← pow_one ζ,map_mul,map_mul,map_mul,map_pow,aeval_X,hR,hP,hQ,hT,pow_one,
      hj,one_smul,one_smul]
    exact eq) hv
  rw [map_mul,map_mul,map_mul,map_pow,aeval_X,hR,hP,hQ,hT,pow_right_comm ζ v,hj,
    ← mul_smul v u,mul_comm v u] at he
  rw [ratio,ratio,← mul_div_assoc,div_eq_div_iff (survives hx hn kill ns (hu.mul_left hv))
    (survives hx hn kill ns hv)]
  exact he

theorem ratio_live (hx : Rational x) (eq : Deck 3 x y) (ns : coeff x s i ≠ 0) :
    ratio x y s i ≠ 0 := by
  apply div_ne_zero _ ns
  intro z
  have h := pair_identity eq (by decide) s i
  rw [z,zero_mul] at h
  exact mul_ne_zero ns (hx.neg _ _ ns) h

theorem fourier_phases (hx : Rational x) (hy : Rational y) (eq : Deck 3 x y)
    (hn : 0 < n) (kill : n • s = 0) (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) i ≠ 0) :
    Phases n (fun u => ratio x y (u • s) i) := by
  have per {u v : ℕ} (e : u ≡ v [MOD n]) : u • s = v • s :=
    nsmul_eq_nsmul_iff_modEq.mpr (e.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill))
  constructor
  · intro u v h
    rw [per h]
  · exact fun hu => ratio_live hx eq (survives hx hn kill ns hu)
  · intro u v w hu hv hw mid
    have nv := survives hx hn kill ns hv
    have d := survive_mul hx hn kill n2 hv
    rw [← ratio_double hx eq nv d]
    exact (ratio_mul hx eq (survives hx hn kill ns hu) (survives hx hn kill ns hw) d
      (by rw [two_nsmul,← add_smul,← add_smul,per mid])).symm
  intro u v r hu hv root e
  rw [one_smul] at e
  exact change_ratio hx hy hn kill ns hu hv root e

assert_kernel_only fourier_phases

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic
