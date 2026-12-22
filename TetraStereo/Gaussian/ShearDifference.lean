import TetraStereo.Gaussian.ShearVariance

/-!
# Graviterra — quantitative continuity of finite score cuts

Only words near the original threshold or with a large squared perturbation
can change their status. The argument uses exact finite counting rather than
a limiting Gaussian distribution or pointwise convergence of the thresholds.
-/

noncomputable section
namespace Graviterra.Shear.Test
open Finset

abbrev Bad (p q : Test) (N : ℕ) :=
  {w : Word (2*N^4) // ¬(0 ≤ p.margin N w ↔ 0 ≤ q.margin N w)}

def displacement (p q : Test) (N : ℕ) : ℝ :=
  Nat.card (p.Bad q N) / (8:ℝ)^(2*N^4)

private lemma indicator_sum {α : Type} [Fintype α] (P : α → Prop)
    [DecidablePred P] (c : ℝ) :
    (∑ x : α, if P x then c else 0) = (Nat.card {x // P x} : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

private lemma indicator_le (a b t δ v : ℝ) (h : 0 ≤ δ) (hv : δ ≤ v) :
    (if ¬ (0 ≤ a - t ↔ 0 ≤ b) then δ^2 else 0) ≤
      (if t - v ≤ a ∧ a < t - v + 3*v then δ^2 else 0) + (a - t - b)^2 := by
  split
  · rename_i e
    split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    rename_i out
    rw [zero_add]
    have d : δ ≤ |a - t - b| := by
      by_cases h0 : 0 ≤ a - t
      · have hb : b < 0 := lt_of_not_ge fun q => e ⟨fun _ => q, fun _ => h0⟩
        have hm : t - v ≤ a := by linarith
        have hg := le_of_not_gt fun u => out ⟨hm,u⟩
        exact le_trans (by linarith) (le_abs_self _)
      have hb : 0 ≤ b := by
        by_contra hn
        exact e ⟨fun x => (h0 x).elim,fun x => (hn x).elim⟩
      have hc : a < t - v + 3*v := by linarith
      have hl : a < t - v := lt_of_not_ge fun u => out ⟨u,hc⟩
      exact le_trans (by linarith) (neg_le_abs _)
    simpa using pow_le_pow_left₀ h d 2
  split <;> positivity

/-- Total cost of bad words in units of the squared strip half-width. -/
theorem displacement_total (p q : Test) (N k : ℕ) {δ : ℝ}
    (h : 0 ≤ δ) (hv : δ ≤ k * p.score.gap) :
    (Nat.card (p.Bad q N) : ℝ) * δ^2 ≤
      (Nat.card (p.score.Band (2*N^4) k (p.threshold N - k*p.score.gap)) : ℝ) * δ^2 +
        (8:ℝ)^(2*N^4) * (N:ℝ)^4 * (p-q).error := by
  have hp (w : Word (2*N^4)) :
      (if ¬ (0 ≤ p.margin N w ↔ 0 ≤ q.margin N w) then δ^2 else 0) ≤
      (if p.threshold N - k*p.score.gap ≤ p.score.value w ∧ p.score.value w <
          p.threshold N - k*p.score.gap + (3*k : ℕ) * p.score.gap then δ^2 else 0) +
        (p.margin N w - q.margin N w)^2 := by
    have h' := indicator_le (p.score.value w) (q.margin N w) (p.threshold N)
      _ _ h hv
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc (3 : ℝ)]
    exact h'
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hp w)
  rw [Finset.sum_add_distrib, indicator_sum, indicator_sum, difference_energy] at hs
  exact hs

theorem displacement_bound (p q : Test) {N k : ℕ} (hN : 0 < N) (hk : 0 < k) {r : ℝ}
    (hr : 0 < r) (hv : r * (N:ℝ)^2 ≤ k * p.score.gap) :
    p.displacement q N ≤ 3 * k / (N:ℝ)^2 + (p-q).error / r^2 := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  let t := p.threshold N - k * p.score.gap
  have hcast :
      (Nat.card (p.score.Band (2*N^4) k t) : ℝ) * (N:ℝ)^2 ≤
        (8:ℝ)^(2*N^4) * (3 * k) := by
    have hi : Nat.card (p.score.Band (2*N^4) k t) * N^2 ≤ 8^(2*N^4) * (3*k) := by
      calc
        _ ≤ (4^(2*N^4) * (3*k * (N^4).centralBinom)) * N^2 :=
          Nat.mul_le_mul_right _ (p.score.band_card (N^4) hk t)
        _ = 4^(2*N^4) * (N^2 * (N^4).centralBinom) * (3*k) := by ring
        _ ≤ 4^(2*N^4) * 2^(2*N^4) * (3*k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (central_scale N))
        _ = _ := by rw [← mul_pow]; norm_num
    exact_mod_cast hi
  have hb := p.displacement_total q N k (by positivity) hv
  have hmul := mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ r^2 * (N:ℝ)^2)
  unfold displacement
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^2 by positivity)
  unfold t at hmul
  linarith only [hb, hmul]

#print axioms displacement_total
#print axioms displacement_bound

end Graviterra.Shear.Test
end
