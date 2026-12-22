import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-!
# Graviterra — local structure of a commutative ring with truncated values

The arithmetic center has a valuation with absorbing endpoint one. Its
nonunits form the nilradical. Each has an exact nilpotence threshold, while
the entire radical need not be nilpotent.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

structure Valued (R : Type) [CommRing R] where
  v : R → ℝ
  bounds : ∀ x, 0 ≤ v x ∧ v x ≤ 1
  mul : ∀ x y, v (x*y) = min 1 (v x + v y)
  add : ∀ x y, min (v x) (v y) ≤ v (x+y)
  zero : ∀ x, v x = 1 ↔ x = 0
  unit : ∀ x, v x = 0 ↔ IsUnit x

namespace Valued

variable {R : Type} [CommRing R] (w : Valued R)

theorem power (x : R) (n : ℕ) : w.v (x^n) = min 1 ((n:ℝ) * w.v x) := by
  induction n with
  | zero =>
    rw [pow_zero,(w.unit 1).mpr isUnit_one,Nat.cast_zero,zero_mul,min_eq_right zero_le_one]
  | succ n ih =>
    rw [pow_succ,w.mul,ih,Nat.cast_succ,add_mul,one_mul]
    rcases le_total 1 ((n:ℝ) * w.v x) with h|h
    · have hx := (w.bounds x).1
      rw [min_eq_left h,min_eq_left (show 1 ≤ 1 + w.v x by linarith),
        min_eq_left (show 1 ≤ (n:ℝ) * w.v x + w.v x by linarith)]
    rw [min_eq_right h]

include w

theorem threshold (x : R) (n : ℕ) : x^n = 0 ↔ 1 ≤ (n:ℝ) * w.v x := by
  rw [← w.zero,w.power,min_eq_left_iff]

theorem nonunit (x : R) : ¬IsUnit x ↔ 0 < w.v x := by
  rw [← w.unit]
  exact ⟨fun h => lt_of_le_of_ne (w.bounds x).1 (Ne.symm h),ne_of_gt⟩

theorem nil_iff (x : R) : IsNilpotent x ↔ ¬IsUnit x := by
  constructor
  · rintro ⟨n,hn⟩ hu
    have h := (w.threshold x n).mp hn
    rw [(w.unit x).mpr hu,mul_zero] at h
    exact one_pos.not_ge h
  intro h
  obtain ⟨n,hn⟩ := exists_nat_gt (1/w.v x)
  exact ⟨n,(w.threshold x n).mpr ((div_lt_iff₀ ((w.nonunit x).mp h)).mp hn).le⟩

theorem localRing [Nontrivial R] : IsLocalRing R := by
  apply IsLocalRing.of_nonunits_add
  intro x y hx hy
  exact (w.nonunit _).mpr <| lt_of_lt_of_le
    (lt_min ((w.nonunit x).mp hx) ((w.nonunit y).mp hy)) (w.add x y)

theorem residue_zero [IsLocalRing R] (x : R) :
    IsLocalRing.residue R x = 0 ↔ IsNilpotent x := by
  rw [w.nil_iff,← IsLocalRing.residue_ne_zero_iff_isUnit,not_not]

theorem residue_eq [IsLocalRing R] (x y : R) :
    IsLocalRing.residue R x = IsLocalRing.residue R y ↔ 0 < w.v (x-y) := by
  rw [← sub_eq_zero,← map_sub,w.residue_zero,w.nil_iff,w.nonunit]

theorem monotone {x y : R} (h : x ∣ y) : w.v x ≤ w.v y := by
  obtain ⟨z,rfl⟩ := h
  rw [w.mul]
  exact le_min (w.bounds x).2 (le_add_of_nonneg_right (w.bounds z).1)

theorem radical_not_nilpotent [IsLocalRing R]
    (all : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∃ x, w.v x = r) :
    ¬IsNilpotent (IsLocalRing.maximalIdeal R) := by
  rintro ⟨n,hn⟩
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hp : 0 < (n:ℝ)+1 := by linarith
  have hr : 0 < 1/((n:ℝ)+1) := div_pos one_pos hp
  obtain ⟨x,hx⟩ := all _ hr.le ((div_le_one hp).mpr (by linarith))
  have hm : x ∈ IsLocalRing.maximalIdeal R :=
    (w.nonunit x).mpr (hx.symm ▸ hr)
  have ht := Ideal.pow_mem_pow hm n
  rw [hn] at ht
  have he := (w.threshold x n).mp ht
  rw [hx,← mul_div_assoc,mul_one] at he
  exact ((div_lt_one hp).mpr (by linarith)).not_ge he

#print axioms power
#print axioms threshold
#print axioms nil_iff
#print axioms localRing
#print axioms residue_eq
#print axioms radical_not_nilpotent

end Valued
end Graviterra.Hat.Arithmetic
