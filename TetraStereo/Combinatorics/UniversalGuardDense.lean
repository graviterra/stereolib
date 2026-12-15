import TetraStereo.Combinatorics.UniversalGuardRadix
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dense terminating units for any base with two distinct prime factors

All integer powers of either prime terminate in this base. In logarithmic
coordinates their products generate a dense additive subgroup.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open Real

theorem independent_logs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    Irrational (log (p : ℝ) / log (q : ℝ)) := by
  rintro ⟨t,ht⟩
  have lp : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  have lq : 0 < log (q : ℝ) := log_pos (by exact_mod_cast hq.one_lt)
  have den : 0 < (t.den : ℝ) := by exact_mod_cast t.den_pos
  rw [Rat.cast_def] at ht
  have e := (div_eq_div_iff den.ne' lq.ne').mp ht
  have num : 0 < (t.num : ℝ) :=
    pos_of_mul_pos_left (e.symm ▸ mul_pos lp den : 0 < (t.num : ℝ) * log (q : ℝ)) lq.le
  have n : 0 < t.num := by exact_mod_cast num
  have cast : (t.num.toNat : ℝ) = (t.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg n.le
  have eq : (p : ℝ)^t.den = (q : ℝ)^t.num.toNat := by
    have p₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have q₀ : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    apply log_injOn_pos (show 0 < (p : ℝ)^t.den by positivity)
      (show 0 < (q : ℝ)^t.num.toNat by positivity)
    rw [log_pow,log_pow,cast,e,mul_comm]
  have eqn : p^t.den = q^t.num.toNat := by exact_mod_cast eq
  have dv : p ∣ q^t.num.toNat := by rw [← eqn]; exact dvd_pow_self _ t.den_pos.ne'
  exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dv))

def logUnits (k : ℕ) : AddSubgroup ℝ where
  carrier := {x | FiniteAt k (exp x) ∧ FiniteAt k (exp (-x))}
  zero_mem' := by
    have one : FiniteAt k 1 := ⟨0,1,by simp⟩
    simpa using And.intro one one
  add_mem' := by
    intro x y hx hy
    change FiniteAt k (exp (x+y)) ∧ FiniteAt k (exp (-(x+y)))
    rw [exp_add,neg_add,exp_add]
    exact ⟨hx.1.mul hy.1,hx.2.mul hy.2⟩
  neg_mem' := by
    intro x hx
    exact ⟨hx.2,by rw [neg_neg]; exact hx.1⟩

theorem log_mem {k p : ℕ} (hp : 0 < p) (d : p ∣ k) : log (p : ℝ) ∈ logUnits k := by
  obtain ⟨m,rfl⟩ := d
  have h : 0 < (p : ℝ) := by exact_mod_cast hp
  change FiniteAt (p*m) (exp (log (p : ℝ))) ∧ FiniteAt (p*m) (exp (-log (p : ℝ)))
  rw [exp_neg,exp_log h]
  exact ⟨⟨0,p,by simp⟩,⟨1,m,by rw [pow_one,Nat.cast_mul,inv_mul_cancel_left₀ h.ne']⟩⟩

theorem units_between {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (dp : p ∣ k) (dq : q ∣ k) {a b : ℝ} (ha : 0 < a) (h : a < b) :
    ∃ r ∈ Set.Ioo a b, FiniteAt k r ∧ FiniteAt k r⁻¹ := by
  have dense : Dense (logUnits k : Set ℝ) := by
    apply (dense_addSubgroupClosure_pair_iff.mpr (independent_logs hp hq ne)).mono
    rw [SetLike.coe_subset_coe,AddSubgroup.closure_le,Set.pair_subset_iff]
    exact ⟨log_mem hp.pos dp,log_mem hq.pos dq⟩
  obtain ⟨x,hx,lo,hi⟩ := dense.exists_between (log_lt_log ha h)
  refine ⟨exp x,⟨(log_lt_iff_lt_exp ha).mp lo,(lt_log_iff_exp_lt (ha.trans h)).mp hi⟩,?_⟩
  rw [← exp_neg]
  exact hx

theorem decimal_between {a b : ℝ} (ha : 0 < a) (h : a < b) :
    ∃ r ∈ Set.Ioo a b, FiniteAt 10 r ∧ FiniteAt 10 r⁻¹ :=
  units_between (p:=2) (q:=5) (by decide) (by decide) (by decide) (by decide) (by decide) ha h

assert_kernel_only independent_logs
assert_kernel_only units_between
assert_kernel_only decimal_between
end TetraStereo.Combinatorics.Universal.Guard.Bridge
