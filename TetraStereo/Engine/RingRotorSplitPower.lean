import TetraStereo.KernelOnly
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power laws and the smoothed kick threshold

A power hypothesis is an eventual two-sided bound with arbitrary positive
constants. This allows oscillatory schedules and arbitrary finite changes.
The deterministic cost is defined directly, including at zero smoothing.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Power
open Filter

/-- Eventually comparable to the inverse power n^p. No restriction on n = 0. -/
def Size (f : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c * (n:ℝ)^(-p) ≤ f n ∧ f n ≤ C * (n:ℝ)^(-p)

/-- The deterministic translation scale, totalized by 0/0 = 0. -/
def cost (κ s t : ℝ) := t^2 / (s+|t|)^(2-κ)

def Diverges (f : ℕ → ℝ) :=
  Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) atTop atTop

variable {f g : ℕ → ℝ} {p q κ : ℝ}

namespace Size

theorem exact_power (p : ℝ) : Size (fun n : ℕ => (n:ℝ)^(-p)) p :=
  ⟨1,1,one_pos,one_pos,Eventually.of_forall (fun _ => by simp)⟩

theorem transfer (hf : Size f p) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ n in atTop, c*f n ≤ g n ∧ g n ≤ C*f n) : Size g p := by
  obtain ⟨a,A,ha,hA,hs⟩ := hf
  refine ⟨c*a,C*A,mul_pos hc ha,mul_pos hC hA,?_⟩
  filter_upwards [h,hs] with n hn ht
  rw [mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left ht.1 hc.le).trans hn.1,
    hn.2.trans (mul_le_mul_of_nonneg_left ht.2 hC.le)⟩

theorem summable_iff (hf : Size f p) : Summable f ↔ 1 < p := by
  obtain ⟨a,A,ha,hA,hs⟩ := hf
  have he : Summable (fun n : ℕ => (n:ℝ)^(-p)) ↔ 1 < p := by
    rw [Real.summable_nat_rpow]
    exact neg_lt_neg_iff
  rw [← he]
  constructor
  · intro h
    apply (h.mul_left a⁻¹).of_norm_bounded_eventually_nat
    filter_upwards [hs] with n hn
    rw [Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ ha]
    exact hn.1
  · intro h
    apply (h.mul_left A).of_norm_bounded_eventually_nat
    filter_upwards [hs] with n hn
    have hpos : 0 ≤ f n := le_trans (by positivity) hn.1
    rw [Real.norm_of_nonneg hpos]
    exact hn.2

theorem diverges_iff (hf : Size f p) (h : ∀ n, 0 ≤ f n) : Diverges f ↔ p ≤ 1 := by
  rw [Diverges,← not_summable_iff_tendsto_nat_atTop_of_nonneg h,hf.summable_iff,not_lt]

theorem add (hf : Size f p) (hg : Size g q) :
    Size (fun n => f n + g n) (min p q) := by
  obtain ⟨a,A,ha,hA,hs⟩ := hf
  obtain ⟨b,B,hb,hB,ht⟩ := hg
  refine ⟨min a b,A+B,lt_min ha hb,add_pos hA hB,?_⟩
  filter_upwards [hs,ht,eventually_ge_atTop 1] with n hn hm hk
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hk
  have uf := Real.rpow_le_rpow_of_exponent_le hn' (neg_le_neg (min_le_left p q))
  have ug := Real.rpow_le_rpow_of_exponent_le hn' (neg_le_neg (min_le_right p q))
  constructor
  · rcases le_total p q with h|h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hn.1)
        (le_trans (by positivity) hm.1)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_of_le (le_trans (by positivity) hn.1)
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hm.1)
  · rw [add_mul]
    exact add_le_add (hn.2.trans (mul_le_mul_of_nonneg_left uf hA.le))
      (hm.2.trans (mul_le_mul_of_nonneg_left ug hB.le))

theorem power (hf : Size f p) {a : ℝ} (ha : 0 ≤ a) :
    Size (fun n => (f n)^a) (p*a) := by
  obtain ⟨c,C,hc,hC,hs⟩ := hf
  refine ⟨c^a,C^a,by positivity,by positivity,?_⟩
  filter_upwards [hs] with n hn
  have hpos : 0 ≤ f n := le_trans (by positivity) hn.1
  rw [← neg_mul,Real.rpow_mul (Nat.cast_nonneg n),
    ← Real.mul_rpow hc.le (by positivity),← Real.mul_rpow hC.le (by positivity)]
  exact ⟨Real.rpow_le_rpow (by positivity) hn.1 ha, Real.rpow_le_rpow hpos hn.2 ha⟩

theorem div (hf : Size f p) (hg : Size g q) :
    Size (fun n => f n / g n) (p-q) := by
  obtain ⟨a,A,ha,hA,hs⟩ := hf
  obtain ⟨b,B,hb,hB,ht⟩ := hg
  refine ⟨a/B,A/b,by positivity,by positivity,?_⟩
  filter_upwards [hs,ht,eventually_ge_atTop 1] with n hn hm hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hk
  have hpos : 0 < g n := lt_of_lt_of_le (by positivity) hm.1
  rw [show -(p-q) = -p - -q by ring,Real.rpow_sub hn',div_mul_div_comm,div_mul_div_comm]
  exact ⟨div_le_div₀ (le_trans (by positivity) hn.1) hn.1 hpos hm.2,
    div_le_div₀ (by positivity) hn.2 (by positivity) hm.1⟩

end Size

variable {s t : ℕ → ℝ}

/-- The competing exponents come from the two possible dominant terms
in the denominator. -/
theorem smoothed_size (hk : κ ≤ 2) (ht : Size (fun n => |t n|) p) (hs : Size s q) :
    Size (fun n => cost κ (s n) (t n)) (max (p*κ) (2*p-(2-κ)*q)) := by
  have he : p*2 - min q p*(2-κ) = max (p*κ) (2*p-(2-κ)*q) := by
    rcases le_total q p with h|h
    · rw [min_eq_left h,max_eq_right (by nlinarith)]
      ring
    · rw [min_eq_right h,max_eq_left (by nlinarith)]
      ring
  have h := (ht.power (by norm_num : (0:ℝ) ≤ 2)).div
    ((hs.add ht).power (sub_nonneg.mpr hk))
  rw [he] at h
  simpa [cost] using h

theorem unsmoothed_size (hk : κ ≤ 2) (ht : Size (fun n => |t n|) p) :
    Size (fun n => cost κ 0 (t n)) (p*κ) := by
  have h := (ht.power (by norm_num : (0:ℝ) ≤ 2)).div
    (ht.power (sub_nonneg.mpr hk))
  rw [show p*2-p*(2-κ) = p*κ by ring] at h
  simpa [cost] using h

theorem cost_nonneg {s : ℝ} (hs : 0 ≤ s) (κ t : ℝ) : 0 ≤ cost κ s t :=
  div_nonneg (sq_nonneg _) (Real.rpow_nonneg (add_nonneg hs (abs_nonneg _)) _)

theorem exponent_iff (hk : 0 < κ) :
    max (p*κ) (2*p-(2-κ)*q) ≤ 1 ↔ p ≤ min (1/κ) ((1+(2-κ)*q)/2) := by
  rw [max_le_iff,le_min_iff,le_div_iff₀ hk,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith)

/-- The scalar exponent in Appendix C measures amplitude decay. -/
theorem smoothed_phase (hk : 0 < κ) (hk' : κ ≤ 2)
    (ht : Size (fun n => |t n|) p) (hs : Size s q) (hs' : ∀ n, 0 ≤ s n) :
    Diverges (fun n => cost κ (s n) (t n)) ↔
      p ≤ min (1/κ) ((1+(2-κ)*q)/2) := by
  rw [(smoothed_size hk' ht hs).diverges_iff (fun n => cost_nonneg (hs' n) _ _),
    exponent_iff hk]

theorem unsmoothed_phase (hk : 0 < κ) (hk' : κ ≤ 2)
    (ht : Size (fun n => |t n|) p) :
    Diverges (fun n => cost κ 0 (t n)) ↔ p ≤ 1/κ := by
  rw [(unsmoothed_size hk' ht).diverges_iff (fun n => cost_nonneg le_rfl _ _),
    le_div_iff₀ hk]

/-- In the rotating model p measures squared amplitude decay. -/
theorem joint_phase (hk : 0 < κ) (hk' : κ ≤ 2)
    (ht : Size (fun n => |t n|) (p/2)) (hs : Size s q) (hs' : ∀ n, 0 ≤ s n) :
    Diverges (fun n => cost κ (s n) (t n)) ↔
      p ≤ min (2/κ) (1+(2-κ)*q) := by
  rw [smoothed_phase hk hk' ht hs hs',le_min_iff,le_min_iff,
    le_div_iff₀ hk,le_div_iff₀ hk]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem joint_unsmoothed_phase (hk : 0 < κ) (hk' : κ ≤ 2)
    (ht : Size (fun n => |t n|) (p/2)) :
    Diverges (fun n => cost κ 0 (t n)) ↔ p ≤ 2/κ := by
  rw [unsmoothed_phase hk hk' ht,le_div_iff₀ hk,le_div_iff₀ hk]
  constructor <;> intro h <;> linarith

assert_kernel_only Size.transfer
assert_kernel_only Size.summable_iff
assert_kernel_only Size.diverges_iff
assert_kernel_only Size.add
assert_kernel_only Size.power
assert_kernel_only Size.div
assert_kernel_only smoothed_size
assert_kernel_only unsmoothed_size
assert_kernel_only cost_nonneg
assert_kernel_only exponent_iff
assert_kernel_only smoothed_phase
assert_kernel_only unsmoothed_phase
assert_kernel_only joint_phase
assert_kernel_only joint_unsmoothed_phase

end TetraStereo.Engine.RingSaddle.Power
end
