import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import TetraStereo.KernelOnly

/-! # Identifying linear stereoisomer population measurements

Each index represents one allowed state. A population is a probability vector
on these states. Linear measurements can pool or weight states in any manner.
The four-word triene model below fixes the indexed support ZZZ, EEZ, EZE, ZEE.
-/

namespace TetraStereo.Combinatorics.StereoPopulation

variable {ι V W : Type*} [Fintype ι]

/-- Physical populations include the boundary of the probability simplex. -/
def IsPopulation (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Every normalized tangent direction is a positive multiple of a difference
of actual populations. Both witnesses may have strictly positive coordinates. -/
theorem zero_sum_population_difference [Nonempty ι] (d : ι → ℝ)
    (hd : ∑ i, d i = 0) :
    ∃ p r : ι → ℝ, ∃ m : ℝ, IsPopulation p ∧ IsPopulation r ∧
      (∀ i, 0 < p i ∧ 0 < r i) ∧ 0 < m ∧ d = m • (p - r) := by
  let base (i : ι) := |d i| + 1
  let m := ∑ i, base i
  have hbase (i : ι) : 0 < base i := by dsimp [base]; linarith [abs_nonneg (d i)]
  have hplus (i : ι) : 0 < base i + d i := by
    dsimp [base]
    linarith [neg_abs_le (d i)]
  have hm : 0 < m := Finset.sum_pos (fun i _ => hbase i) Finset.univ_nonempty
  let p (i : ι) := m⁻¹ * (base i + d i)
  let r (i : ι) := m⁻¹ * base i
  have hp (i : ι) : 0 < p i := mul_pos (inv_pos.mpr hm) (hplus i)
  have hr (i : ι) : 0 < r i := mul_pos (inv_pos.mpr hm) (hbase i)
  refine ⟨p, r, m, ⟨fun i => (hp i).le, ?_⟩, ⟨fun i => (hr i).le, ?_⟩,
    fun i => ⟨hp i, hr i⟩, hm, ?_⟩
  · simp only [p, ← Finset.mul_sum, Finset.sum_add_distrib, hd, add_zero]
    exact inv_mul_cancel₀ hm.ne'
  · simp only [r, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  · funext i
    change d i = m * (m⁻¹ * (base i + d i) - m⁻¹ * base i)
    rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul, add_sub_cancel_left]

variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- An invisible direction that changes the contrast produces two distinct
strictly positive normalized populations with the same measurements. -/
theorem positive_ambiguity_of_kernel_direction [Nonempty ι] (measure : (ι → ℝ) →ₗ[ℝ] V)
    (contrast : (ι → ℝ) →ₗ[ℝ] W) (d : ι → ℝ) (hd : ∑ i, d i = 0)
    (invisible : measure d = 0) (changes : contrast d ≠ 0) :
    ∃ p r, IsPopulation p ∧ IsPopulation r ∧ (∀ i, 0 < p i ∧ 0 < r i) ∧
      measure p = measure r ∧ contrast p ≠ contrast r := by
  obtain ⟨p, r, m, hp, hr, positive, hm, repr⟩ := zero_sum_population_difference d hd
  refine ⟨p, r, hp, hr, positive, ?_, ?_⟩
  · rw [repr, map_smul, map_sub] at invisible
    have same := congrArg (fun v : V => m⁻¹ • v) invisible
    simpa only [smul_smul, inv_mul_cancel₀ hm.ne', one_smul, smul_zero, sub_eq_zero] using same
  · intro same
    apply changes
    rw [repr, map_smul, map_sub, same, sub_self, smul_zero]

/-- A contrast is globally identifiable on the probability simplex exactly
when it kills every invisible zero-sum change in the state populations. -/
theorem identifiable_iff_kernel (measure : (ι → ℝ) →ₗ[ℝ] V)
    (contrast : (ι → ℝ) →ₗ[ℝ] W) :
    (∀ p r, IsPopulation p → IsPopulation r → measure p = measure r →
      contrast p = contrast r) ↔
      ∀ d, (∑ i, d i) = 0 → measure d = 0 → contrast d = 0 := by
  constructor
  · intro identified d hd invisible
    rcases isEmpty_or_nonempty ι with empty | inhabited
    · have dz : d = 0 := funext fun i => empty.false i |>.elim
      rw [dz, map_zero]
    · by_contra changes
      obtain ⟨p, r, hp, hr, _, same, different⟩ :=
        positive_ambiguity_of_kernel_direction measure contrast d hd invisible changes
      exact different (identified p r hp hr same)
  · intro kills p r hp hr same
    have hd : ∑ i, (p - r) i = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp.2, hr.2, sub_self]
    have hz := kills (p - r) hd (by rw [map_sub, same, sub_self])
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

/-- Populations for the fixed even-E support, in indexed word order. -/
structure TrienePopulation where
  zzz : ℝ
  eez : ℝ
  eze : ℝ
  zee : ℝ

def TrienePopulation.Nonnegative (p : TrienePopulation) : Prop :=
  0 ≤ p.zzz ∧ 0 ≤ p.eez ∧ 0 ≤ p.eze ∧ 0 ≤ p.zee

/-- Unit total and the three site-specific E fractions. -/
def TrienePopulation.Fits (p : TrienePopulation) (a b c : ℝ) : Prop :=
  p.zzz + p.eez + p.eze + p.zee = 1 ∧
  p.eez + p.eze = a ∧ p.eez + p.zee = b ∧ p.eze + p.zee = c

/-- The affine inverse is defined on every triple, including infeasible data. -/
noncomputable def trieneInverse (a b c : ℝ) : TrienePopulation :=
  ⟨1 - (a + b + c) / 2, (a + b - c) / 2, (a + c - b) / 2, (b + c - a) / 2⟩

theorem triene_fits_iff (p : TrienePopulation) (a b c : ℝ) :
    p.Fits a b c ↔ p = trieneInverse a b c := by
  constructor
  · rcases p with ⟨z, x, y, w⟩
    rintro ⟨norm, ha, hb, hc⟩
    change z + x + y + w = 1 at norm
    change x + y = a at ha
    change x + w = b at hb
    change y + w = c at hc
    unfold trieneInverse
    congr 1 <;> linarith
  · rintro rfl
    unfold TrienePopulation.Fits trieneInverse
    dsimp only
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The four inequalities are necessary and sufficient even at zero weights. -/
theorem triene_feasible_iff (a b c : ℝ) :
    (∃ p : TrienePopulation, p.Nonnegative ∧ p.Fits a b c) ↔
      a + b + c ≤ 2 ∧ c ≤ a + b ∧ b ≤ a + c ∧ a ≤ b + c := by
  constructor
  · rintro ⟨p, nonneg, fits⟩
    rw [(triene_fits_iff p a b c).mp fits] at nonneg
    rcases nonneg with ⟨hz, hx, hy, hw⟩
    change 0 ≤ 1 - (a + b + c) / 2 at hz
    change 0 ≤ (a + b - c) / 2 at hx
    change 0 ≤ (a + c - b) / 2 at hy
    change 0 ≤ (b + c - a) / 2 at hw
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hz, hx, hy, hw⟩
    refine ⟨trieneInverse a b c, ?_, (triene_fits_iff _ _ _ _).mpr rfl⟩
    unfold TrienePopulation.Nonnegative trieneInverse
    dsimp only
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A zero population identifies its exact bounding plane. -/
theorem triene_zero_iff_facet (a b c : ℝ) :
    let p := trieneInverse a b c
    (p.zzz = 0 ↔ a + b + c = 2) ∧ (p.eez = 0 ↔ a + b = c) ∧
    (p.eze = 0 ↔ a + c = b) ∧ (p.zee = 0 ↔ b + c = a) := by
  dsimp only [trieneInverse]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

/-- Number of true sites in an indexed binary configuration. -/
def siteWeight (x : ι → Bool) : ℕ := ∑ i, (x i).toNat

/-- The parity classes are indexed by 0 (even) and 1 (odd). -/
abbrev ParityWords (ι : Type*) [Fintype ι] (k : ℕ) :=
  {x : ι → Bool // siteWeight x % 2 = k}

/-- Simultaneous complementation preserves the two classes separately when
the number of sites is even, so parity is invariant under this relabelling. -/
theorem complement_preserves_parity (even : Fintype.card ι % 2 = 0) (x : ι → Bool) :
    siteWeight (fun i => !(x i)) % 2 = siteWeight x % 2 := by
  have total : siteWeight x + siteWeight (fun i => !(x i)) = Fintype.card ι := by
    unfold siteWeight
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : ι, 1 := Finset.sum_congr rfl fun i _ => by
        change (x i).toNat + (!(x i)).toNat = 1
        cases x i <;> rfl
      _ = _ := by simp
  omega

section CoordinateFlip

variable [DecidableEq ι]

/-- Toggle a single site, retaining all other site readings. -/
def flipSite (i : ι) (x : ι → Bool) (j : ι) : Bool :=
  if j = i then !(x j) else x j

omit [Fintype ι] in
private theorem flipSite_involutive (i : ι) : Function.Involutive (flipSite i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flipSite, h]

theorem even_iff_flip_odd (i : ι) (x : ι → Bool) :
    siteWeight x % 2 = 0 ↔ siteWeight (flipSite i x) % 2 = 1 := by
  have expand (y : ι → Bool) : siteWeight y =
      (y i).toNat + ∑ j ∈ Finset.univ.erase i, (y j).toNat :=
    (Finset.univ.add_sum_erase (fun j => (y j).toNat) (Finset.mem_univ i)).symm
  have rest : (∑ j ∈ Finset.univ.erase i, (flipSite i x j).toNat) =
      ∑ j ∈ Finset.univ.erase i, (x j).toNat :=
    Finset.sum_congr rfl fun j hj => by simp [flipSite, (Finset.mem_erase.mp hj).1]
  rw [expand x, expand (flipSite i x), rest]
  cases h : x i <;> simp [flipSite, h, Bool.toNat] <;> omega

/-- Toggling one distinguished coordinate bijects the even and odd words. -/
def parityFlipEquiv (i : ι) : ParityWords ι 0 ≃ ParityWords ι 1 :=
  (show (ι → Bool) ≃ (ι → Bool) from
    ⟨flipSite i, flipSite i, flipSite_involutive i, flipSite_involutive i⟩).subtypeEquiv
    (even_iff_flip_odd i)

theorem parity_classes_equinumerous (i : ι) :
    Fintype.card (ParityWords ι 0) = Fintype.card (ParityWords ι 1) :=
  Fintype.card_congr (parityFlipEquiv i)

/-- Every response insensitive to one coordinate has equal totals on the two
parity classes. Equal class sizes then also give equal uniform means. -/
theorem parity_response_sum_eq {A : Type*} [AddCommMonoid A]
    (i : ι) (response : (ι → Bool) → A) (stable : ∀ x, response x = response (flipSite i x)) :
    (∑ x : ParityWords ι 0, response x.val) = ∑ x : ParityWords ι 1, response x.val :=
  Fintype.sum_equiv (parityFlipEquiv i) _ _ fun x => stable x.val

/-- In particular, every response depending only on a proper subset of sites
has the same total in both ensembles. A response may be a joint-event indicator. -/
theorem parity_response_eq_on_proper_subset {A : Type*} [AddCommMonoid A]
    (S : Set ι) (proper : S ≠ Set.univ) (response : (ι → Bool) → A)
    (depends : ∀ x y, (∀ j ∈ S, x j = y j) → response x = response y) :
    (∑ x : ParityWords ι 0, response x.val) = ∑ x : ParityWords ι 1, response x.val := by
  obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem S).mp proper
  apply parity_response_sum_eq i response
  intro x
  apply depends
  intro j hj
  have ne : j ≠ i := fun h => hi (h ▸ hj)
  simp [flipSite, ne]

end CoordinateFlip

assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.zero_sum_population_difference
assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.positive_ambiguity_of_kernel_direction
assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.identifiable_iff_kernel
assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.triene_fits_iff
assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.triene_feasible_iff
assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.triene_zero_iff_facet

assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.complement_preserves_parity
assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.even_iff_flip_odd
assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.parityFlipEquiv
assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.parity_classes_equinumerous
assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.parity_response_sum_eq
assert_kernel_only TetraStereo.Combinatorics.StereoPopulation.parity_response_eq_on_proper_subset

end TetraStereo.Combinatorics.StereoPopulation
