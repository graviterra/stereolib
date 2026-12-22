import TetraStereo.Combinatorics.FourLawRSNineOrbit

/-!
# Exact contraction to the largest relevant marked sets

For a ring of positive size, count all frames sending a prescribed set of
offsets to marks. Different frames producing the same word count separately.
The step is a unit, equivalently any nonzero step for prime size.
-/

namespace TetraStereo.Four.TopDegree
open Finset Law.Spectral Law.Spectral.Anchor
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {n m k : ℕ} [NeZero n] {x y : ZMod n → Bool}

/-- Count affine maps sending every offset in T to a true site. -/
def countMaps (x : ZMod n → Bool) (T : Finset (ZMod n)) : ℕ :=
  (Nine.occurrences x T).card

theorem countMaps_spec (x : ZMod n → Bool) (T : Finset (ZMod n)) :
    countMaps x T =
      (univ.filter (fun u : Mount n => ∀ i ∈ T, x (u.2 + i * u.1.val) = true)).card := by
  unfold countMaps Nine.occurrences
  apply congrArg Finset.card
  ext u
  simp [Nine.support, Finset.subset_iff, ones, place, step]

private theorem size (x : ZMod n → Bool) (u : Mount n) :
    (Nine.support x u).card = (ones x).card :=
  Nine.orbit_size (y := x) (mem_image_of_mem _ (mem_univ u))

private theorem as_sum (x : ZMod n → Bool) (T : Finset (ZMod n)) :
    countMaps x T = ∑ u : Mount n, if T ⊆ Nine.support x u then 1 else 0 := by
  simp [countMaps, Nine.occurrences]

/-- Each frame counted at T admits exactly k - |T| one-site extensions. -/
theorem contraction (x : ZMod n → Bool) (T : Finset (ZMod n)) :
    (∑ i ∈ univ \ T, countMaps x (insert i T)) =
      ((ones x).card - T.card) * countMaps x T := by
  simp_rw [as_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : T ⊆ Nine.support x u
  · have e : ((univ \ T).filter (fun i => insert i T ⊆ Nine.support x u)) =
        Nine.support x u \ T := by
      ext i
      simp [insert_subset_iff, h, and_comm]
    rw [sum_boole, e, card_sdiff_of_subset h, size, if_pos h, mul_one]
    simp
  · rw [if_neg h, mul_zero]
    refine sum_eq_zero fun i _ => if_neg ?_
    exact fun a => h (insert_subset_iff.mp a).2

theorem above_weight (x : ZMod n → Bool) (T : Finset (ZMod n))
    (h : (ones x).card < T.card) : countMaps x T = 0 := by
  rw [as_sum]
  refine sum_eq_zero fun u _ => if_neg ?_
  intro a
  exact h.not_ge ((card_le_card a).trans (size x u).le)

/-- Recover every lower count by descending induction. Counts above k vanish. -/
theorem all_counts (hx : (ones x).card = k) (hy : (ones y).card = k)
    (top : ∀ T : Finset (ZMod n), T.card = min m k → countMaps x T = countMaps y T)
    (T : Finset (ZMod n)) (le : T.card ≤ m) : countMaps x T = countMaps y T := by
  by_cases big : k < T.card
  · rw [above_weight x T (by omega), above_weight y T (by omega)]
  suffices down : ∀ r : ℕ, ∀ U : Finset (ZMod n), U.card + r = min m k →
      countMaps x U = countMaps y U by
    exact down (min m k - T.card) T (by omega)
  intro r
  induction r with
  | zero => exact fun U h => top U h
  | succ r ih =>
    intro U h
    have e : (∑ i ∈ univ \ U, countMaps x (insert i U)) =
        ∑ i ∈ univ \ U, countMaps y (insert i U) := by
      refine sum_congr rfl fun i hi => ih (insert i U) ?_
      rw [card_insert_of_notMem (mem_sdiff.mp hi).2]
      omega
    rw [contraction, contraction, hx, hy] at e
    exact mul_left_cancel₀ (by omega : k - U.card ≠ 0) e

theorem total_marks (x : ZMod n → Bool) (T : Finset (ZMod n)) :
    Anchor.total (allUp T) x = (countMaps x T : ℝ) := by
  simp only [countMaps, Anchor.total, Nine.indicator, sum_boole, Nine.occurrences, Nine.support]

theorem counts_of_scans (ev : Even m) (same : wt x = wt y) (ub : wt x ≠ wt (flip x))
    (eq : scans m x = scans m y) (T : Finset (ZMod n)) (le : T.card ≤ m) :
    countMaps x T = countMaps y T := by
  apply Nat.cast_injective (R := ℝ)
  rw [← total_marks, ← total_marks]
  apply Spacing.oriented ev same ub eq
    (Order.sum' (f := fun u w => allUp T (place w u)) univ
      (Anchor.cost ((match_order T).raise le)))
  intro a d w
  change ∑ u, allUp T (place (place w (d,a)) u) = _
  simp_rw [Anchor.change]
  exact Equiv.sum_comp (slide (d,a)) (fun u => allUp T (place w u))

/- Carry an extra constraint T through the spin expansion. Inserting an
already constrained site has no effect, so repeated offsets are included. -/
private def joint (L : List (ZMod n)) (T : Finset (ZMod n)) (x : ZMod n → Bool) :=
  ∑ u : Mount n, product L (place x u) * allUp T (place x u)

private theorem joint_cons (i : ZMod n) (L : List (ZMod n)) (T : Finset (ZMod n))
    (x : ZMod n → Bool) :
    joint (i :: L) T x = 2 * joint L (insert i T) x - joint L T x := by
  have ins (z : ZMod n → Bool) :
      allUp (insert i T) z = raw i z * allUp T z := by
    have b : raw i z = if i ∈ ones z then 1 else 0 := by simp [raw, ones]
    rw [b, Nine.indicator, Nine.indicator]
    by_cases hi : i ∈ ones z <;> simp [insert_subset_iff, hi]
  have bit (z : ZMod n → Bool) : spin (z i) = 2 * raw i z - 1 := by
    cases h : z i <;> norm_num [spin, raw, h]
  unfold joint
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [cons_prod, bit, ins]
  ring

private theorem spin_totals
    (all : ∀ T : Finset (ZMod n), T.card ≤ m → countMaps x T = countMaps y T)
    (L : List (ZMod n)) (le : L.length ≤ m) :
    Anchor.total (product L) x = Anchor.total (product L) y := by
  have e (K : List (ZMod n)) (T : Finset (ZMod n)) (h : T.card + K.length ≤ m) :
      joint K T x = joint K T y := by
    induction K generalizing T with
    | nil =>
      have a := all T (by simpa using h)
      simpa only [joint, nil_prod, one_mul, Anchor.total] using
        ((total_marks x T).trans ((congrArg (Nat.cast (R := ℝ)) a).trans
          (total_marks y T).symm))
    | cons i K ih =>
      rw [List.length_cons] at h
      have b := card_insert_le i T
      rw [joint_cons, joint_cons, ih (insert i T) (by omega), ih T (by omega)]
  simpa only [joint, allUp, prod_empty, mul_one, Anchor.total] using
    e L ∅ (by simpa using le)

private theorem expanded_totals
    (all : ∀ T : Finset (ZMod n), T.card ≤ m → countMaps x T = countMaps y T)
    {f : Scalar n} (h : Expansion m f) :
    Anchor.total f x = Anchor.total f y := by
  induction h with
  | term c L le =>
    have a := spin_totals all L le
    simp only [Anchor.total, ← mul_sum] at a ⊢
    rw [a]
  | add _ _ a b =>
    simp only [Anchor.total, sum_add_distrib] at a b ⊢
    rw [a, b]
  | sub _ _ a b =>
    simp only [Anchor.total, sum_sub_distrib] at a b ⊢
    rw [a, b]

/-- The reverse implication needs neither a weight nor a parity hypothesis. -/
theorem scans_of_counts
    (all : ∀ T : Finset (ZMod n), T.card ≤ m → countMaps x T = countMaps y T) :
    scans m x = scans m y := by
  apply equivalence.mpr
  intro f o s
  have a := expanded_totals all (expand o)
  have e (z : ZMod n → Bool) :
      Anchor.total f z = (Fintype.card (Mount n) : ℝ) * f z := by
    simp only [Anchor.total, place, s.affine, sum_const, card_univ, nsmul_eq_mul]
  rw [e, e] at a
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card (Mount n) : ℝ) ≠ 0) a

/-- On a fixed minority layer, one homogeneous level of marked-set counts
is equivalent to the full repeated-offset parity measurement. -/
theorem parity_iff_top (ev : Even m) (pos : 0 < m)
    (hx : (ones x).card = k) (hy : (ones y).card = k) (minor : 2 * k < n) :
    parityCounts m x = parityCounts m y ↔
      ∀ T : Finset (ZMod n), T.card = min m k → countMaps x T = countMaps y T := by
  rw [one_arity ev pos]
  constructor
  · intro eq T h
    have same : wt x = wt y := by rw [wt_card, wt_card, hx, hy]
    have ub : wt x ≠ wt (flip x) := by
      rw [wt_flip, wt_card, hx]
      have lt : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast minor
      linarith
    exact counts_of_scans ev same ub eq T (by omega)
  · intro top
    exact scans_of_counts (all_counts hx hy top)

assert_kernel_only countMaps_spec
assert_kernel_only contraction
assert_kernel_only all_counts
assert_kernel_only counts_of_scans
assert_kernel_only scans_of_counts
assert_kernel_only parity_iff_top
#print axioms parity_iff_top

end
end TetraStereo.Four.TopDegree
