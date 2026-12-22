import TetraStereo.Gaussian.ShearDifference
import Mathlib.Data.Real.Archimedean

/-!
# Graviterra — one rational test approximates a real score cut at all large depths

For d positive the disagreement occupies at most 13/d of the word coordinates,
simultaneously at every depth N ≥ d. The approximation may depend on the weights
and threshold but is independent of the depth and of the free ultrafilter.
-/

noncomputable section
namespace Graviterra.Shear.Test

lemma rational_square (x : ℝ) {δ : ℝ} (h : 0 < δ) :
    ∃ q : ℚ, (x-q)^2 ≤ δ^2 := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x-δ < x by linarith)
  exact ⟨q,pow_le_pow_left₀ (by linarith) (by linarith) 2⟩

lemma rational_error (p : Test) {δ : ℝ} (h : 0 < δ) :
    ∃ q : Params ℚ, (p - rational q).error ≤ 7 * δ^2 := by
  obtain ⟨a,ha⟩ := rational_square p.1 h
  obtain ⟨b,hb⟩ := rational_square p.2.1 h
  obtain ⟨c,hc⟩ := rational_square p.2.2.1 h
  obtain ⟨t,ht⟩ := rational_square p.2.2.2 h
  refine ⟨(a,b,c,t),?_⟩
  simp only [rational,error,variance,Prod.fst_sub,Prod.snd_sub]
  linarith only [ha,hb,hc,ht]

lemma constant_value (p : Test) (h : p.score.gap = 0) {m : ℕ} (w : Word m) :
    p.score.value w = 0 := by
  have he (x y : Site) : p.score.site x = p.score.site y := by
    apply le_antisymm
    · simpa only [h, mul_zero, add_zero] using p.score.site_le x y
    · simpa only [h, mul_zero, add_zero] using p.score.site_le y x
  have hd := he (true,true,true) (false,false,false)
  simp [score, triple, signed] at hd
  apply Finset.sum_eq_zero
  intro i _
  rw [he _ (true,true,true)]
  simp [score, triple, signed]
  linarith

lemma constant_exact (p : Test) (h : p.score.gap = 0) :
    ∃ q : Params ℚ, ∀ N : ℕ, 0 < N → p.displacement (rational q) N = 0 := by
  let q : Params ℚ := (0,0,0,if p.2.2.2 ≤ 0 then 0 else 1)
  have hq {m : ℕ} (w : Word m) : (rational q).score.value w = 0 := by
    simp [score, weighted_sum, triple, signed, rational, q]
  refine ⟨q,fun N hN => ?_⟩
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hm (w : Word (2*N^4)) : 0 ≤ p.margin N w ↔ 0 ≤ (rational q).margin N w := by
    rw [margin, margin, p.constant_value h, hq, sub_nonneg, sub_nonneg]
    unfold threshold
    by_cases ht : p.2.2.2 ≤ 0
    · simp [q, rational, ht, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (N:ℝ)) ht]
    have ht' := mul_pos (sq_pos_of_pos hn) (lt_of_not_ge ht)
    simp [q, rational, ht, not_le.mpr ht', not_le.mpr (sq_pos_of_pos hn)]
  haveI : IsEmpty (p.Bad (rational q) N) := ⟨fun w => w.property (hm w.val)⟩
  rw [displacement, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

private lemma choose_width {N d : ℕ} (hd : 0 < d) (hN : d ≤ N) :
    ∃ k : ℕ, 0 < k ∧ N^2 ≤ k*d ∧ k*d ≤ 2*N^2 := by
  refine ⟨N^2/d+1, Nat.succ_pos _, ?_, ?_⟩
  · exact ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le
  rw [add_mul, one_mul, two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (hN.trans (Nat.le_self_pow (by decide) _))

lemma control (p q : Test) {N d : ℕ} (hpos : 0 < p.score.gap) (hd : 0 < d) (hN : d ≤ N) :
    p.displacement q N ≤ 6 / d + (p-q).error / (p.score.gap / (d:ℝ))^2 := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let r := p.score.gap / d
  have hr : 0 < r := div_pos hpos hd'
  have hn : (0:ℝ) < N := hd'.trans_le (Nat.cast_le.mpr hN)
  obtain ⟨k,hk,hl,hu⟩ := choose_width hd hN
  have hl' : (N:ℝ)^2 ≤ k * (d:ℝ) := by exact_mod_cast hl
  have hu' : (k:ℝ)*d ≤ 2*(N:ℝ)^2 := by exact_mod_cast hu
  have hv : r * (N:ℝ)^2 ≤ k * p.score.gap := by
    unfold r
    field_simp
    linarith only [hl']
  have h₁ : 3 * (k:ℝ) / (N:ℝ)^2 ≤ 6 / d := by
    field_simp
    linarith only [hu']
  exact (p.displacement_bound q (hd.trans_le hN) hk hr hv).trans (add_le_add h₁ (le_refl _))

/-- Simultaneous rational approximation of a single test. -/
theorem rational_test (p : Test) {d : ℕ} (hd : 0 < d) :
    ∃ q : Params ℚ, ∀ N : ℕ, d ≤ N → p.displacement (rational q) N ≤ 13 / d := by
  rcases p.score.nonneg.eq_or_lt with h0 | hpos
  · obtain ⟨q,hq⟩ := p.constant_exact h0.symm
    refine ⟨q, fun N hN => ?_⟩
    rw [hq N (hd.trans_le hN)]
    positivity
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let r := p.score.gap / d
  have hr : 0 < r := div_pos hpos hd'
  obtain ⟨q,hq⟩ := p.rational_error (div_pos hr hd')
  refine ⟨q,fun N hN => ?_⟩
  have h₂ : (p - rational q).error / r^2 ≤ 7 / (d:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < r^2)).mpr
    refine hq.trans ?_
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    field_simp
    linarith only [hd1]
  refine (p.control (rational q) hpos hd hN).trans ?_
  refine (add_le_add (le_refl _) h₂).trans_eq ?_
  rw [← add_div]
  norm_num

#print axioms constant_exact
#print axioms rational_test

end Graviterra.Shear.Test
end
