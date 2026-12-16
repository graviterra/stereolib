import TetraStereo.Combinatorics.UniversalRecoverCritical
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

/-!
# Separation against every rival in the four-prime family

All weights, errors and counts are measured in units of n/35. Each
surviving row has capacity 35ℓ/(pq) before additions. We check real
intervals, without discretizing the weight or error budget.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Critical
open Finset
noncomputable section

def label (p : ℕ) := p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7

def source (p k : ℕ) : ℝ := 35*k/(p : ℝ)

def admissible (p k : ℕ) (z s : ℝ) : Prop :=
  source p k ≤ z+s ∧ z ≤ source p k+s

def lo (p k : ℕ) (z s : ℝ) : ℝ :=
  let a := (z + source p k - s)/2
  a^2/k + (z-a)^2/((p:ℝ)-k)

def hi (p q l : ℕ) (z s : ℝ) : ℝ :=
  let r := source q l/p
  let b := (z - source q l + s)/2
  r * (z + b) + b^2

set_option maxHeartbeats 6000000 in
/-- At five units of damage, all but the two single pulses retain
a gap of at least 45/16. The quadratic tests use two tangent lines
and the secant bound z² ≤ z (y + 5) on a feasible interval. -/
theorem regular_margin {p q k l : ℕ} {z : ℝ}
    (hp : label p) (hq : label q) (pq : p < q)
    (hk : 0 < k) (kp : k < p) (hl : 0 < l) (lq : l < q)
    (hz : 0 ≤ z) (half : z ≤ 35/2)
    (x : admissible p k z 5) (y : admissible q l z 5)
    (ex : ¬ (p = 5 ∧ q = 7 ∧ k = 1 ∧ l = 1)) :
    hi p q l z 5 + 45/16 ≤ lo p k z 5 := by
  have sec := mul_nonneg hz (sub_nonneg.mpr y.2)
  have t₁ := sq_nonneg (z - 5)
  have t₂ := sq_nonneg (z - 14)
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> try omega
  all_goals
    interval_cases k <;> interval_cases l <;> try omega
    all_goals
      norm_num [admissible, lo, hi, source] at x y sec ⊢
      linarith only [x,y,hz,half,sec,t₁,t₂]

theorem side {p k : ℕ} {z s : ℝ} (hk : 0 < k) (kp : k < p) (hp : p ≤ 5)
    (hz : 0 ≤ z) (half : z ≤ 35/2) (hs : s ≤ 5) :
    (k:ℝ)*z ≤ p*((z + source p k - s)/2) := by
  have p0 : 0 < (p:ℝ) := by exact_mod_cast lt_trans hk kp
  have p5 : (p:ℝ) ≤ 5 := by exact_mod_cast hp
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have eq : p * source p k = 35*(k:ℝ) := by
    unfold source
    field_simp
  rcases le_total (2*(k:ℝ)) p with a|a
  · linarith only [eq, mul_nonneg (sub_nonneg.mpr a) hz,
      mul_le_mul_of_nonneg_left hs p0.le, p5, k1]
  linarith only [eq, mul_le_mul_of_nonneg_left half (sub_nonneg.mpr a),
    mul_le_mul_of_nonneg_left hs p0.le, p0]

theorem mass_mono {P K A B z : ℝ} (k : 0 < K) (p : K < P)
    (sideA : K*z ≤ P*A) (ab : A ≤ B) :
    A^2/K + (z-A)^2/(P-K) ≤ B^2/K + (z-B)^2/(P-K) := by
  have pos := sub_pos.mpr p
  have h := mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ P*(B+A)-2*K*z by
    linarith only [sideA, mul_le_mul_of_nonneg_left ab (k.trans p).le])
  field_simp
  linarith only [h]

/-- Concentrating additions in a single class bounds the damaged
moment, independent of the number of partially emptied rows. -/
theorem rival {p q l : ℕ} {z : ℝ} (h d : Fin p → ℝ)
    (hs : ∀ i, 0 ≤ h i ∧ h i ≤ source q l/p) (hd : ∀ i, 0 ≤ d i)
    (mass : (∑ i, h i) + (∑ i, d i) = z)
    (damage : source q l - (∑ i, h i) + (∑ i, d i) ≤ 5) :
    (∑ i, (h i+d i)^2) ≤ hi p q l z 5 := by
  let r := source q l/p
  let b := (z - source q l + 5)/2
  let D := ∑ i, d i
  have bD : D ≤ b := by unfold D b; linarith only [damage, mass]
  have D0 : 0 ≤ D := sum_nonneg (fun i _ => hd i)
  have r0 : 0 ≤ r := by
    unfold r source
    exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have per (i : Fin p) : (h i + d i)^2 ≤ r*(h i+2*d i) + (d i)^2 := by
    have cap : h i ≤ r := (hs i).2
    linarith only [mul_nonneg (sub_nonneg.mpr cap)
      (show 0 ≤ h i + 2*d i by linarith [(hs i).1, hd i])]
  have sum := sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum] at sum
  have base : (∑ i, (h i+d i)^2) ≤ r*((∑ i, h i)+2*D)+D^2 :=
    sum.trans (add_le_add_right (sum_sq_le_sq_sum_of_nonneg (fun i _ => hd i)) _)
  change _ ≤ r*(z+b)+b^2
  have mz : (∑ i, h i) + D = z := mass
  exact base.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith only [mz,bD]) r0)
    (pow_le_pow_left₀ D0 bD 2))

theorem all_separate {p q k l : ℕ} {z s : ℝ}
    (hp : label p) (hq : label q) (pq : p < q)
    (hk : 0 < k) (kp : k < p) (hl : 0 < l) (lq : l < q)
    (hz : 0 ≤ z) (half : z ≤ 35/2) (radius : s < sigma)
    (x : admissible p k z s) (y : admissible q l z s)
    (h d : Fin p → ℝ)
    (hs : ∀ i, 0 ≤ h i ∧ h i ≤ source q l/p) (hd : ∀ i, 0 ≤ d i)
    (mass : (∑ i, h i) + (∑ i, d i) = z)
    (damage : source q l - (∑ i, h i) + (∑ i, d i) ≤ s) :
    (∑ i, (h i+d i)^2) < lo p k z s := by
  have s5 := (radius.trans threshold.2.1).le
  by_cases ex : p = 5 ∧ q = 7 ∧ k = 1 ∧ l = 1
  · rcases ex with ⟨rfl,rfl,rfl,rfl⟩
    norm_num [source] at hs damage
    have strict := separates h d hs hd mass damage radius
    convert strict using 1
    norm_num [lo,lower,source]
    ring
  have small : p ≤ 5 := by unfold label at hp hq; omega
  have wide (p k : ℕ) (a : admissible p k z s) : admissible p k z 5 := by
    unfold admissible at *
    constructor <;> linarith only [a,s5]
  have margin := regular_margin hp hq pq hk kp hl lq hz half (wide p k x) (wide q l y) ex
  have ub := rival h d hs hd mass (damage.trans s5)
  have lb : lo p k z 5 ≤ lo p k z s := by
    apply mass_mono (by exact_mod_cast hk) (by exact_mod_cast kp)
    · exact side hk kp small hz half le_rfl
    linarith only [s5]
  linarith only [ub,margin,lb]

assert_kernel_only regular_margin
assert_kernel_only side
assert_kernel_only mass_mono
assert_kernel_only rival
assert_kernel_only all_separate
end
end TetraStereo.Combinatorics.Universal.Recover.Critical
