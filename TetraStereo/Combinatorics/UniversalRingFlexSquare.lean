import TetraStereo.Combinatorics.UniversalRingFlexLower
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

/-!
# Exact equality-only query cost for dihedral groups of square prime-power degree

Sample the short backwards run of rotations and the stride run of
reflections. Cross pairs visit every reflection. In the square prime-power
case the within-row differences suffice for every rotation membership
test, although many rotations may never occur as differences. This
attains the lower bound forced by the cross pairs alone.

The sample is fixed in advance, the probe orbit is free, and every
subgroup of the ambient dihedral group is a possible explanation.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex.Square
open DihedralGroup Finset

variable {n m q : ℕ}

/-- Every sample separating all subgroups must witness all n reflections
as differences of a rotation and a reflection. -/
theorem lower [NeZero n] {B : Finset (DihedralGroup n)} (h : Separates B) :
    4 * n ≤ B.card ^ 2 := by
  let S := univ.image (sr : ZMod n → DihedralGroup n)
  have size : S.card = n := by
    unfold S
    rw [card_image_of_injective _ (fun _ _ e => sr.inj e),
      card_univ,ZMod.card]
  let positive : DihedralGroup n → Prop
    | r _ => True
    | sr _ => False
  refine (Nat.mul_le_mul_left 4 size.ge).trans (reflection_lower h S ?_ positive ?_)
  · intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact ⟨by rw [one_def]; simp only [ne_eq,reduceCtorEq,not_false_eq_true],sr_mul_self i⟩
  intro a b hab
  obtain ⟨i,_,e⟩ := mem_image.mp hab
  cases a <;> cases b <;> simp [positive] at e ⊢

/-- m short rotations and q long reflections. -/
def sample (n m q : ℕ) : Finset (DihedralGroup n) :=
  ((range m).image fun i : ℕ => r (-(i : ZMod n))) ∪
    ((range q).image fun j => sr ((m*j : ℕ) : ZMod n))

theorem sample_card : (sample n m q).card ≤ m + q := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans (card_range _).le
  exact card_image_le.trans (card_range _).le

theorem short {i : ℕ} (hi : i < m) : r (-(i : ZMod n)) ∈ sample n m q :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))

theorem long {j : ℕ} (hj : j < q) : sr ((m*j : ℕ) : ZMod n) ∈ sample n m q :=
  mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))

def Visible (n m q : ℕ) (g : DihedralGroup n) : Prop :=
  ∃ a ∈ sample n m q, ∃ b ∈ sample n m q, a * b⁻¹ = g

theorem sees_reflection [NeZero n] (size : n ≤ m*q) (i : ZMod n) :
    Visible n m q (sr i) := by
  have bound := i.val_lt.trans_le size
  have pos : 0 < m := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt bound)
  have low : i.val / m < q := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])
  refine ⟨_,long low,_,short (Nat.mod_lt i.val pos),?_⟩
  rw [inv_r,neg_neg,sr_mul_r,← Nat.cast_add,Nat.div_add_mod,ZMod.natCast_zmod_val]

/-- Within either row the available exponents include all values below m
and all multiples of m below n. -/
theorem sees_rotation [NeZero n] (size : n ≤ m*q) (d : ℕ) (lt : d < n)
    (form : d < m ∨ m ∣ d) : Visible n m q (r (d : ZMod n)) := by
  have prod := (NeZero.pos n).trans_le size
  rcases form with h | ⟨k,rfl⟩
  · refine ⟨_,short (Nat.pos_of_mul_pos_right prod),_,short h,?_⟩
    rw [Nat.cast_zero,neg_zero,inv_r,neg_neg,r_mul_r,zero_add]
  have low := Nat.lt_of_mul_lt_mul_left (lt.trans_le size)
  refine ⟨_,long (Nat.pos_of_mul_pos_left prod),_,long low,?_⟩
  rw [Nat.mul_zero,Nat.cast_zero,inv_sr,sr_mul_sr,sub_zero]

/-- A hidden subgroup contains a rotation exactly when it contains the
one indexed by the gcd, by Bézout. Normality is unnecessary. -/
theorem gcd_test (H : Subgroup (DihedralGroup n)) (j : ℕ) :
    r (j : ZMod n) ∈ H ↔ r ((Nat.gcd n j : ℕ) : ZMod n) ∈ H := by
  rw [← r_one_pow,← r_one_pow]
  constructor
  · intro h
    rw [← zpow_natCast,Nat.gcd_eq_gcd_ab,zpow_add,zpow_mul,zpow_mul,
      zpow_natCast,zpow_natCast,r_one_pow_n,one_zpow,one_mul]
    exact H.zpow_mem h _
  intro h
  obtain ⟨d,e⟩ := Nat.gcd_dvd_right n j
  rw [e,pow_mul]
  exact H.pow_mem h d

theorem sufficient [NeZero n] (size : n ≤ m*q)
    (divisors : ∀ d : ℕ, d ∣ n → d < m ∨ m ∣ d) :
    Separates (sample n m q) := by
  intro H K data
  have same {g : DihedralGroup n} (seen : Visible n m q g) : g ∈ H ↔ g ∈ K := by
    obtain ⟨a,ha,b,hb,rfl⟩ := seen
    exact data a ha b hb
  apply Subgroup.ext
  rintro (i | i)
  · by_cases zero : i.val = 0
    · rw [← ZMod.natCast_zmod_val i,zero,Nat.cast_zero,r_zero]
      exact iff_of_true H.one_mem K.one_mem
    have d := Nat.gcd_dvd_left n i.val
    have lt := (Nat.le_of_dvd (Nat.pos_of_ne_zero zero)
      (Nat.gcd_dvd_right n i.val)).trans_lt i.val_lt
    rw [← ZMod.natCast_zmod_val i,gcd_test,gcd_test K]
    exact same (sees_rotation size _ lt (divisors _ d))
  exact same (sees_reflection size i)

theorem prime_power_divisors {p k : ℕ} (hp : p.Prime) (d : ℕ)
    (hd : d ∣ (p^k)^2) : d < p^k ∨ p^k ∣ d := by
  rw [← pow_mul] at hd
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  rcases lt_or_ge j k with lt | le
  · exact .inl (Nat.pow_lt_pow_right hp.one_lt lt)
  exact .inr (pow_dvd_pow p le)

/-- The optimum is attained by a single explicit sample for every prime
p and exponent k. Its degree is n = p^(2k). -/
theorem optimal {p : ℕ} (hp : p.Prime) (k : ℕ) :
    let m := p^k
    let B := sample (m^2) m m
    Separates B ∧ B.card = 2*m ∧
    ∀ T : Finset (DihedralGroup (m^2)), Separates T → 2*m ≤ T.card := by
  intro m B
  haveI : NeZero (m^2) := ⟨pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)⟩
  have sep : Separates B :=
    sufficient (pow_two m).le (prime_power_divisors hp)
  have bound (T : Finset (DihedralGroup (m^2))) (h : Separates T) : 2*m ≤ T.card := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow]
    exact lower h
  exact ⟨sep,le_antisymm (sample_card.trans (two_mul m).ge) (bound B sep),bound⟩

assert_kernel_only lower
assert_kernel_only sample_card
assert_kernel_only short
assert_kernel_only long
assert_kernel_only sees_reflection
assert_kernel_only sees_rotation
assert_kernel_only gcd_test
assert_kernel_only sufficient
assert_kernel_only prime_power_divisors
assert_kernel_only optimal

end TetraStereo.Combinatorics.RingBoundary.Flex.Square
