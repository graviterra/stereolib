import TetraStereo.Gaussian.ShearSphere

/-!
# Graviterra — a fixed test represents any sequence of real weights and thresholds

After positive rescaling, the sequence has a nonzero ultralimit. At a nonzero
limiting score, control disagreement by a strip and a second moment. At a pure
threshold, the same second moment suffices by itself.
-/

noncomputable section
namespace Graviterra.Shear.Test
open Filter Topology

lemma threshold_ne_zero (p : Test) (hp : p ≠ 0) (h : p.score.gap = 0) :
    p.2.2.2 ≠ 0 := by
  have he := p.energy 1 0
  simp [p.constant_value h, variance] at he
  intro ht
  apply hp
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ht))
  all_goals
    change _ = (0:ℝ)
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2.1]

theorem constant_control (p q : Test) (hp : p ≠ 0) (h : p.score.gap = 0)
    {N : ℕ} (hN : 0 < N) : p.displacement q N ≤ (p-q).error / (p.2.2.2)^2 := by
  classical
  have ht := p.threshold_ne_zero hp h
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  let P (w : Word (2*N^4)) := ¬ (0 ≤ p.margin N w ↔ 0 ≤ q.margin N w)
  have hw (w : Word (2*N^4)) :
      (if P w then (N:ℝ)^4 * (p.2.2.2)^2 else 0) ≤
        (p.margin N w - q.margin N w)^2 := by
    split
    · rename_i e
      have he : (N:ℝ)^4 * (p.2.2.2)^2 = (p.margin N w)^2 := by
        rw [margin, p.constant_value h, threshold]
        ring
      rw [he]
      by_cases ha : 0 ≤ p.margin N w
      · have hb : q.margin N w < 0 := lt_of_not_ge fun hb => e ⟨fun _ => hb,fun _ => ha⟩
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hb.le]
      have hb : 0 ≤ q.margin N w := by
        by_contra hh
        exact e ⟨fun x => (ha x).elim,fun x => (hh x).elim⟩
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hb]
    exact sq_nonneg _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hw w)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, difference_energy] at hs
  change (Nat.card (p.Bad q N) : ℝ) * _ ≤ _ at hs
  unfold displacement
  rw [div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero ht)]
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^4 by positivity)
  linarith only [hs]

theorem eventually_cost {l : Filter ℕ} (hl : l ≤ atTop) {a : Test} (ha : a ≠ 0)
    {p : ℕ → Test} (h : Tendsto p l (𝓝 a)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in l, a.displacement (p n) (n+1) ≤ ε := by
  have small (r : ℝ) {δ : ℝ} (hd : 0 < δ) : ∀ᶠ n in l, (a-p n).error / r ≤ δ := by
    have ht := (tendsto_error h).div_const r
    rw [zero_div] at ht
    exact ht.eventually (ge_mem_nhds hd)
  rcases a.score.nonneg.eq_or_lt with h0 | hpos
  · exact (small _ he).mono fun n hn =>
      (a.constant_control (p n) ha h0.symm (Nat.succ_pos n)).trans hn
  obtain ⟨d,hd⟩ := exists_nat_gt (6 / (ε/2))
  have hd' : (0:ℝ) < d := lt_trans (by positivity) hd
  have h₁ : (6:ℝ) / d ≤ ε/2 :=
    ((div_lt_iff₀ hd').mpr (by rwa [mul_comm (ε/2), ← div_lt_iff₀ (half_pos he)])).le
  filter_upwards [(eventually_ge_atTop d).filter_mono hl,
    small ((a.score.gap / (d:ℝ))^2) (half_pos he)] with n hn h₂
  exact (a.control (p n) hpos (Nat.cast_pos.mp hd') (hn.trans (Nat.le_succ _))).trans
    ((add_le_add h₁ h₂).trans_eq (add_halves ε))

lemma unitTest_displacement (p q : Test) (N : ℕ) :
    p.displacement q.unitTest N = p.displacement q N := by
  unfold displacement Bad
  simp_rw [unitTest_iff]

/-- A depth-dependent test can be frozen with asymptotically negligible loss. -/
theorem freeze (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) (p : ℕ → Test) :
    ∃ a : Test, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in (u : Filter ℕ), a.displacement (p n) (n+1) ≤ ε := by
  obtain ⟨a,ha,ht⟩ := unit_limit u p
  refine ⟨a,fun _ he => ?_⟩
  simpa only [unitTest_displacement] using eventually_cost hu ha ht he

#print axioms constant_control
#print axioms eventually_cost
#print axioms freeze

end Graviterra.Shear.Test
end
