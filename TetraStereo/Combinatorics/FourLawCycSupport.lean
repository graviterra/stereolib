import TetraStereo.Combinatorics.FourLawCycUnits

/-! From the unit phases to a Laurent polynomial of bandwidth two. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {n : ℕ} {i : I}

variable {c z : ℂ}

/-- Clearing two negative powers yields exponents from zero to four. -/
theorem support (hx : Rational x) (eq : Deck 3 x y)
    (hn : 0 < n) (d : 6 ∣ n) (kill : n • s = 0)
    (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) i ≠ 0)
    (hc : c^n = 1) (hz : z ≠ 0)
    (units : ∀ u : ℕ, u.Coprime n → ∃ e : ℕ, (e = 0 ∨ e = 2) ∧ (u+1)%6 = e ∧
      z * ratio x y (u • s) i = z^e * c^u)
    (bad : ¬ ∃ k : ℕ, 0 < k ∧ ratio x y s i ^ k = 1)
    (k : ℕ) (hk : coeff x (k • s) i ≠ 0) :
    ∃ e : ℕ, e ≤ 4 ∧ k+2 ≡ e [MOD 6] ∧
      z^2 * ratio x y (k • s) i = z^e * c^k := by
  have per {u v : ℕ} (e : u ≡ v [MOD n]) : u • s = v • s :=
    nsmul_eq_nsmul_iff_modEq.mpr (e.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill))
  by_cases even : 2 ∣ k
  · obtain ⟨u,v,hu,hv,uv⟩ := two_units n (k/2) hn.ne'
    rw [Nat.mul_div_cancel' even] at uv
    obtain ⟨a,ha,ea,ua⟩ := units u hu
    obtain ⟨b,hb,eb,vb⟩ := units v hv
    have six : (u+v)%6=k%6 := uv.of_dvd d
    refine ⟨a+b,by omega,by unfold Nat.ModEq; omega,?_⟩
    rw [ratio_mul hx eq (survives hx hn kill ns hu) (survives hx hn kill ns hv) hk
      (by rw [← add_smul,per uv]),← power hc uv,pow_add,pow_add,sq,
      mul_mul_mul_comm,ua,vb]
    ring
  have nt : ¬ 3 ∣ k := fun ht => bad (odd_extra hx eq ns n2 even ht hk hn kill)
  obtain ⟨u,v,hu,hv,uv⟩ := odd_units n k hn.ne' even
  obtain ⟨a,ha,ea,ua⟩ := units u hu
  obtain ⟨b,hb,eb,vb⟩ := units v hv
  have six : (u+2*v)%6=k%6 := uv.of_dvd d
  have nv := survive_mul hx hn kill n2 hv
  have mid : u • s + 2 • v • s = k • s := by rw [← mul_smul,← add_smul,per uv]
  refine ⟨a+2*b-1,by omega,by unfold Nat.ModEq; omega,?_⟩
  rw [ratio_mul hx eq (survives hx hn kill ns hu) nv hk mid,
      ratio_double hx eq (survives hx hn kill ns hv) nv]
  apply mul_right_cancel₀ hz
  calc
    _ = (z * ratio x y (u • s) i) * (z * ratio x y (v • s) i)^2 := by ring
    _ = (z^(a+2*b-1)*c^k)*z := by
      rw [ua,vb,← power hc uv,pow_add c,mul_comm 2 v,pow_mul c,
          mul_right_comm (z^(a+2*b-1)),← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ a+2*b),
          pow_add z,mul_comm 2 b,pow_mul z]
      ring

assert_kernel_only support

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic
