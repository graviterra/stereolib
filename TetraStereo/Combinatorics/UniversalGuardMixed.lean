import TetraStereo.Combinatorics.UniversalGuardDense

/-!
# Exact critical tilts for terminating units in every radix

In an odd base one half does not terminate. The numerator difference
after clearing powers of the base is even because both factors of an
odd power are odd. Thus the same critical-tilt criterion applies.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge

theorem radix_critical {k : ℕ} {r : ℝ} (l : 0 < r) (h : r ≤ 1)
    (hr : FiniteAt k r) (hi : FiniteAt k r⁻¹) : FiniteAt k (critical r) := by
  have g : r ≤ r⁻¹ := by rw [← one_div,le_div_iff₀ l]; nlinarith
  have e : critical r = (r⁻¹-r)*(1/2) := by unfold critical; field_simp
  rw [e]
  rcases Nat.even_or_odd k with ⟨m,hm⟩ | odd
  · refine (hi.sub hr g).mul ⟨1,m,?_⟩
    rw [pow_one,hm,Nat.cast_add]
    ring
  obtain ⟨i,a,u⟩ := hr
  obtain ⟨j,c,v⟩ := hi
  have eq : a*c = k^(i+j) := by
    have z : (a:ℝ)*c = (k:ℝ)^(i+j) := by
      rw [← u,← v,mul_mul_mul_comm,mul_inv_cancel₀ l.ne',one_mul,pow_add]
    exact_mod_cast z
  have both : Odd a ∧ Odd c := Nat.odd_mul.mp (eq.symm ▸ odd.pow : Odd (a*c))
  have le : a*k^j ≤ c*k^i := by
    have z : (a:ℝ)*k^j ≤ (c:ℝ)*k^i := by
      rw [← u,← v,mul_right_comm r]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g (by positivity))
        (by positivity)
    exact_mod_cast z
  obtain ⟨m,hm⟩ := Nat.Odd.sub_odd (both.2.mul (odd.pow (n:=i))) (both.1.mul (odd.pow (n:=j)))
  have z : (c:ℝ)*k^i - (a:ℝ)*k^j = (m:ℝ)+m := by
    have d := congrArg Nat.cast (α:=ℕ) (β:=ℝ) hm
    rw [Nat.cast_sub le] at d
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add] using d
  rw [← u,← v] at z
  refine ⟨i+j,m,?_⟩
  rw [pow_add]
  linarith only [z]

theorem radix_between {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (dp : p ∣ k) (dq : q ∣ k) {a b : ℝ} (ha : 0 < a) (h : a < b) (hb : b ≤ 1) :
    ∃ r ∈ Set.Ioo a b, FiniteAt k r ∧ FiniteAt k (critical r) := by
  obtain ⟨r,u,v,t⟩ := units_between hp hq ne dp dq ha h
  exact ⟨r,u,v,radix_critical (ha.trans u.1) (u.2.le.trans hb) v t⟩

assert_kernel_only radix_critical
assert_kernel_only radix_between
end TetraStereo.Combinatorics.Universal.Guard.Bridge
