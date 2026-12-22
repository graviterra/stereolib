import TetraStereo.KernelOnly
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! Linking exponents by a shift in a prime-power quotient. -/
namespace TetraStereo.Four.Law.Spectral.Reduction

/-- Reduction modulo a positive integer is transitive on units under
multiplication by units. The modulus one is allowed. -/
private theorem unit_multiple {m r t : ℕ} [NeZero m] (hr : r.Coprime m)
    (ht : t.Coprime m) : ∃ u : ℕ, u.Coprime m ∧ t ≡ u*r [MOD m] := by
  let v : (ZMod m)ˣ := ZMod.unitOfCoprime t ht * (ZMod.unitOfCoprime r hr)⁻¹
  refine ⟨v.val.val,ZMod.val_coe_unit_coprime v,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
  have e : v * ZMod.unitOfCoprime r hr = ZMod.unitOfCoprime t ht := by
    simp [v]
  simpa only [Units.val_mul,ZMod.coe_unitOfCoprime] using congrArg Units.val e.symm

/-- Once the common factor e has been removed, either n or n+i is a unit
modulo the prime power. The same multiplier works before cancellation. -/
theorem link_exponents {e q a i n : ℕ} (prime : q.Prime) (pos : 0 < e)
    (dd : e ∣ i) (nd : ¬e*q ∣ i) (dn : e ∣ n) :
    ∃ j u : ℕ, (j=0 ∨ j=i) ∧ u.Coprime (q^a) ∧ (n+j) ≡ u*i [MOD e*q^a] := by
  obtain ⟨r,rfl⟩ := dd
  obtain ⟨s,rfl⟩ := dn
  haveI : NeZero (q^a) := ⟨pow_ne_zero a prime.ne_zero⟩
  have nr : ¬q ∣ r := fun h => nd ((Nat.mul_dvd_mul_iff_left pos).mpr h)
  have hr : r.Coprime (q^a) := prime.coprime_pow_of_not_dvd nr
  by_cases hs : q ∣ s
  · have nt : ¬q ∣ s+r := fun h => nr ((Nat.dvd_add_right hs).mp h)
    obtain ⟨u,hu,he⟩ := unit_multiple hr (prime.coprime_pow_of_not_dvd nt)
    refine ⟨e*r,u,Or.inr rfl,hu,?_⟩
    rw [← Nat.mul_add,Nat.mul_left_comm u e r]
    exact he.mul_left' e
  obtain ⟨u,hu,he⟩ := unit_multiple hr (prime.coprime_pow_of_not_dvd hs)
  refine ⟨0,u,Or.inl rfl,hu,?_⟩
  rw [add_zero,Nat.mul_left_comm u e r]
  exact he.mul_left' e

theorem shift_odd_div {h i : ℕ} (ho : Odd h) (d : h ∣ i) (ev : Even i) : 2*h ∣ i :=
  ho.coprime_two_left.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp ev) d

assert_kernel_only link_exponents
assert_kernel_only shift_odd_div
#print axioms link_exponents
#print axioms shift_odd_div
end TetraStereo.Four.Law.Spectral.Reduction
