import TetraStereo.Gaussian.PrimaryLaw
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Graviterra — optimal agreement and one-occurrence kernel tomography

The two laws are those of a hidden operator and an old comparison map.
We optimize the agreement functional of PRIMARY.md (8) over the entire
space of comparison laws. A single length-one companion is optimal, and the
values against individual companion laws distinguish all kernel profiles.
-/

noncomputable section
namespace Graviterra.Primary
open Filter Finset Topology

variable {ι : Type*}

theorem exists_max_summable [Nonempty ι] {f : ι → ℝ}
    (hn : ∀ i, 0 ≤ f i) (hs : Summable f) :
    ∃ i, ∀ j, f j ≤ f i := by
  by_cases h : ∃ i, 0 < f i
  · obtain ⟨i, hi⟩ := h
    have hf := eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually_lt_const hi)
    obtain ⟨j, hj, hmax⟩ := Set.exists_max_image _ f hf ⟨i, lt_irrefl _⟩
    refine ⟨j, fun k => ?_⟩
    by_cases hk : f k < f i
    · exact hk.le.trans (le_of_not_gt hj)
    · exact hmax k hk
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, fun j => (le_of_not_gt fun hj => h ⟨j, hj⟩).trans (hn _)⟩

namespace Law

def companion (p : ι) (k : ℕ) : Law ι := by
  classical
  let W : Weights ι :=
    { atom q i := if i = k then (if q = p then 1 else 0) else 0
      nonneg := by intros; split_ifs <;> norm_num
      series q := (hasSum_ite_eq k (if q = p then (1:ℝ) else 0)).summable
      bound s := by
        simp only [tsum_ite_eq]
        rw [sum_ite_eq']
        split <;> norm_num }
  exact W.law

theorem companion_eq (p q : ι) (k n : ℕ) :
    ((companion p k).primary q).w n = by
      classical exact if q = p then share n k else 0 := by
  classical
  simp [companion, Weights.law, Weights.kernel, ite_mul]

variable (D : Law ι) (degree : ι → ℕ)

def score (p : ι) := (D.primary p).w 1 / (degree p : ℝ)

def agreementPart (L : Law ι) (p : ι) : ℝ :=
  ∑' i, D.weights.atom p i / ((i:ℝ)+1) * ((L.primary p).w (i+1) / degree p)

def agreement (L : Law ι) := ∑' p, D.agreementPart degree L p

theorem score_nonneg (p : ι) : 0 ≤ D.score degree p :=
  div_nonneg ((D.primary p).nonneg 1) (by positivity)

theorem score_summable (hd : ∀ p, 1 ≤ degree p) : Summable (D.score degree) := by
  refine Summable.of_nonneg_of_le (D.score_nonneg degree) (fun p => ?_)
    D.weights.mass_series
  exact (div_le_self ((D.primary p).nonneg 1)
    (show (1:ℝ) ≤ degree p by exact_mod_cast hd p)).trans ((D.primary p).w_le_mass 1)

theorem first_step (p : ι) :
    HasSum (fun i => D.weights.atom p i / ((i:ℝ)+1)) ((D.primary p).w 1) := by
  simpa only [Nat.zero_le, if_true, Profile.step, (D.primary p).zero, sub_zero] using
    D.step_recovery p 0

theorem part_nonneg (L : Law ι) (p : ι) : 0 ≤ D.agreementPart degree L p :=
  tsum_nonneg (fun i => mul_nonneg
    (div_nonneg (D.weights.nonneg p i) (by positivity))
    (div_nonneg ((L.primary p).nonneg _) (by positivity)))

theorem part_le (L : Law ι) (p : ι) :
    D.agreementPart degree L p ≤ D.score degree p * (L.primary p).mass := by
  have h := (D.first_step p).mul_right ((L.primary p).mass / (degree p:ℝ))
  have hle (i : ℕ) : D.weights.atom p i / ((i:ℝ)+1) *
      ((L.primary p).w (i+1) / degree p) ≤
      D.weights.atom p i / ((i:ℝ)+1) * ((L.primary p).mass / degree p) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ((L.primary p).w_le_mass _) (by positivity))
      (div_nonneg (D.weights.nonneg p i) (by positivity))
  have hn (i : ℕ) : 0 ≤ D.weights.atom p i / ((i:ℝ)+1) *
      ((L.primary p).w (i+1) / degree p) :=
    mul_nonneg (div_nonneg (D.weights.nonneg p i) (by positivity))
      (div_nonneg ((L.primary p).nonneg _) (by positivity))
  have t := (Summable.of_nonneg_of_le hn hle h.summable).tsum_le_tsum hle h.summable
  rw [h.tsum_eq] at t
  unfold agreementPart score
  convert t using 1
  ring

theorem agreement_le (L : Law ι) (p : ι)
    (hm : ∀ q, D.score degree q ≤ D.score degree p) :
    D.agreement degree L ≤ D.score degree p := by
  apply Real.tsum_le_of_sum_le (D.part_nonneg degree L)
  intro s
  calc
    _ ≤ ∑ q ∈ s, D.score degree p * (L.primary q).mass := by
      exact sum_le_sum fun q _ => (D.part_le degree L q).trans
        (mul_le_mul_of_nonneg_right (hm q) (L.primary q).mass_nonneg)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (D.score_nonneg degree _) (L.mass_bound s)

theorem companion_probe (p : ι) (k : ℕ) :
    D.agreement degree (companion p k) =
      (D.primary p).w (k+1) / (((k:ℝ)+1) * degree p) := by
  classical
  unfold agreement
  rw [tsum_eq_single p]
  · unfold agreementPart
    rw [← ((D.primary p).recover (k+1)).tsum_eq, ← tsum_div_const]
    apply tsum_congr
    intro i
    rw [companion_eq, if_pos rfl]
    change D.weights.atom p i / _ * _ = D.weights.atom p i * _ / _
    unfold share
    rw [min_comm (i+1) (k+1)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro q hq
    simp only [agreementPart, companion_eq, if_neg hq, zero_div, mul_zero, tsum_zero]

theorem optimum [Nonempty ι] (hd : ∀ p, 1 ≤ degree p) :
    ∃ p, D.agreement degree (companion p 0) = D.score degree p ∧
      (∀ q, D.score degree q ≤ D.score degree p) ∧
      ∀ L, D.agreement degree L ≤ D.score degree p := by
  obtain ⟨p, hp⟩ := exists_max_summable (D.score_nonneg degree) (D.score_summable degree hd)
  exact ⟨p, by simp [companion_probe, score], hp, fun L => D.agreement_le degree L p hp⟩

theorem probes_injective (D' : Law ι) (hd : ∀ p, 1 ≤ degree p)
    (h : ∀ p i, D.agreement degree (companion p i) =
      D'.agreement degree (companion p i)) : D = D' := by
  apply ext_w
  intro p k
  cases k with
  | zero => rw [(D.primary p).zero, (D'.primary p).zero]
  | succ i =>
    have h' := h p i
    rw [companion_probe, companion_probe] at h'
    have hp := hd p
    exact (div_left_inj' (show ((i:ℝ)+1) * degree p ≠ 0 by positivity)).mp h'

end Law
end Graviterra.Primary

#print axioms Graviterra.Primary.Law.companion_probe
#print axioms Graviterra.Primary.Law.optimum
#print axioms Graviterra.Primary.Law.probes_injective
