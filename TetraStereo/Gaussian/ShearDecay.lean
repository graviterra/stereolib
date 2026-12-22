import TetraStereo.Gaussian.ShearStage
import TetraStereo.Gaussian.ShearHeat
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Graviterra — vanishing scalar agreement, uniformly over varying shifts

Every stage has the original cardinal normalization. The number of tensor
slots and the modulus depth may tend to infinity in any relative order.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Topology

variable {V : Type*} [AddCommGroup V]

/-- Normalized kernel length, the deficit of normalized image length. -/
def defect (A : AddMonoid.End V) : ℝ :=
  Real.log (Nat.card A.ker) / Real.log (Nat.card V)

theorem defect_nonneg (A : AddMonoid.End V) : 0 ≤ defect A :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem log_card_stage (N m : ℕ) :
    Real.log (Nat.card (Stage N m)) = (8:ℝ)^m * (N * Real.log 2) := by
  rw [card_stage, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow]
  norm_num
  ring

/-- Unnormalized bits per coordinate, in natural logarithmic units. -/
def q (N : ℕ) (a : ℤ) (m k : ℕ) : ℝ :=
  Real.log (K (U N m) a k) / 8^m

lemma K_pos [Finite V] (A : AddMonoid.End V) (a : ℤ) (k : ℕ) : 0 < K A a k :=
  null_pos _

lemma logK_le [Finite V] (A : AddMonoid.End V) (a : ℤ) (k : ℕ) {u : ℕ}
    (h : K A a k ≤ u) : Real.log (K A a k) ≤ Real.log u :=
  Real.log_le_log (Nat.cast_pos.mpr (K_pos _ _ _)) (Nat.cast_le.mpr h)

theorem q_heat (N : ℕ) (a : ℤ) : Heat (N * Real.log 2) (q N a) where
  nonneg m k := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  bound m k := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 8^m)).mpr
    rw [mul_comm, ← log_card_stage]
    exact logK_le _ _ _ (null_le _)
  start m := by simp [q, K]
  mono m k := by
    have h : K (U N (m+1)) a k ≤ K (U N m) a k ^ 8 := K_slot_mono (U N m) a k
    have le := logK_le _ _ _ h
    rw [Nat.cast_pow, Real.log_pow] at le
    unfold q
    rw [pow_succ (8:ℝ)]
    field_simp
    norm_num at le
    linarith only [le]
  step m k := by
    have le := logK_le _ _ _ (U_recurrence N m a k)
    have hp (j : ℕ) : (0:ℝ) < K (U N m) a j := Nat.cast_pos.mpr (K_pos _ _ _)
    have hp₀ := hp k
    have hp₁ := hp (k + 1)
    have hp₂ := hp (k + 2)
    push_cast at le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at le
    push_cast at le
    have c := Real.log_le_self (by positivity : (0:ℝ) ≤ ((k:ℝ)+1) * 2)
    have e := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 8^m)
    unfold q
    rw [pow_succ (8:ℝ)]
    field_simp
    linarith only [le, e]

/-- A simultaneous finite bound for every integer scalar at this stage.
Every scalar of ℤ/(2^N) has such a representative. -/
theorem uniform_shift {N m t : ℕ} (hN : 0 < N) (hm : 0 < m) (ht : 0 < t) (a : ℤ) :
    defect (U N m - (a : AddMonoid.End (Stage N m))) ≤
      1 / (t : ℝ) + 2 * ((t : ℝ)-1) / m + ((t : ℝ)^2 - 1) / (3 * (N * Real.log 2)) := by
  have hB : 0 < (N : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos one_lt_two)
  have h := (q_heat N a).estimate hm ht hB
  rw [q, K, pow_one, null, div_div] at h
  unfold defect
  rw [log_card_stage]
  exact h

/-- The auxiliary shift a may depend on the stage. The result is valid for all
filters along which both scales diverge and therefore for all free ultrafilters
on the canonical sequence with m(N)=2N^4. -/
theorem shift_tendsto {ι : Type*} {l : Filter ι} {N m : ι → ℕ}
    (hN : Tendsto N l atTop) (hm : Tendsto m l atTop) (a : ι → ℤ) :
    Tendsto (fun i => defect (U (N i) (m i) - (a i : AddMonoid.End (Stage (N i) (m i)))))
      l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun i =>
    hb.trans_le (defect_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / ε)
  have ht' : 0 < t := Nat.cast_pos.mp ((one_div_pos.mpr hε).trans ht)
  have he : 1 / (t : ℝ) < ε :=
    (div_lt_iff₀ (Nat.cast_pos.mpr ht')).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp ht)
  have limm : Tendsto (fun i => (m i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm
  have limN : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have lim : Tendsto (fun i =>
      1 / (t : ℝ) + 2 * ((t : ℝ)-1) / m i +
        ((t : ℝ)^2 - 1) / (3 * (N i * Real.log 2))) l (𝓝 (1 / (t : ℝ))) := by
    have den := (limN.atTop_mul_const (Real.log_pos one_lt_two)).const_mul_atTop
      (by norm_num : (0:ℝ) < 3)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := 1 / (t : ℝ))).add
        ((tendsto_const_nhds (x := 2 * ((t : ℝ)-1))).div_atTop limm) |>.add
          ((tendsto_const_nhds (x := (t : ℝ)^2 - 1)).div_atTop den)
  filter_upwards [hN.eventually (eventually_gt_atTop 0), hm.eventually (eventually_gt_atTop 0),
    lim.eventually (gt_mem_nhds he)] with i hi hj h
  exact lt_of_le_of_lt (uniform_shift hi hj ht' (a i)) h

#print axioms q_heat
#print axioms uniform_shift
#print axioms shift_tendsto

end Graviterra.Shear
end
