import TetraStereo.Combinatorics.FourLawIncidence
import TetraStereo.Combinatorics.FourLawSZBounds

/-! The fixed spin sum gives a recurrence on the Boolean lattice.
Two neighbouring even levels suffice without repeating offsets. -/
namespace TetraStereo.Four.Distinct
open Finset Law Law.Spectral Law.Spectral.Anchor Law.Spectral.Split.Fourfold
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {n m : ℕ} [NeZero n] {x y : ZMod n → Bool}

def bitProd (S : Finset (ZMod n)) (w : ZMod n → Bool) := ∏ i ∈ S, spin (w i)

def signal (x : ZMod n → Bool) (S : Finset (ZMod n)) := Anchor.total (bitProd S) x

def level (m : ℕ) (x y : ZMod n → Bool) :=
  ∀ S : Finset (ZMod n), S.card = m → signal x S = signal y S

/-- Only distinct offsets. At even orders this counts odd numbers of marked sites. -/
def negatives (x : ZMod n → Bool) (S : Finset (ZMod n)) : ℕ :=
  ∑ u : Mount n, if bitProd S (place x u) = -1 then 1 else 0

theorem physical (x : ZMod n → Bool) (S : Finset (ZMod n)) :
    signal x S = (Fintype.card (Mount n) : ℝ) - 2 * negatives x S := by
  have each (w : ZMod n → Bool) : bitProd S w = 1 ∨ bitProd S w = -1 := by
    induction S using Finset.induction_on with
    | empty => simp [bitProd]
    | @insert i S hi ih =>
      rw [show bitProd (insert i S) w = spin (w i) * bitProd S w from prod_insert hi]
      rcases ih with h|h <;> cases a : w i <;> simp [spin,h]
  have a : (Fintype.card (Mount n) : ℝ) = ∑ _u : Mount n, (1:ℝ) := by simp
  rw [a,negatives,signal,Anchor.total]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rcases each (place x u) with h|h <;> norm_num [h]

theorem level_iff (m : ℕ) :
    level m x y ↔ ∀ S : Finset (ZMod n), S.card = m → negatives x S = negatives y S := by
  simp only [level,physical,sub_right_inj,mul_right_inj' (show (2:ℝ) ≠ 0 by norm_num),
    Nat.cast_inj]

omit [NeZero n] in
private theorem delete (w : ZMod n → Bool) (S : Finset (ZMod n)) (i : ZMod n) (hi : i ∈ S) :
    spin (w i) * bitProd S w = bitProd (S.erase i) w := by
  unfold bitProd
  rw [← mul_prod_erase S (fun a => spin (w a)) hi, ← mul_assoc, spin_sq, one_mul]

private theorem frame (w : ZMod n → Bool) (S : Finset (ZMod n)) :
    (2 * wt w - n) * bitProd S w =
    (∑ i ∈ univ \ S, bitProd (insert i S) w) + ∑ i ∈ S, bitProd (S.erase i) w := by
  have s : (2 * wt w - n) = ∑ i, spin (w i) := by
    have e (i : ZMod n) : spin (w i) = 2 * raw i w - 1 := by
      cases h : w i <;> norm_num [spin,raw,h]
    simp only [e,wt,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,ZMod.card,mul_one]
  rw [s,sum_mul,← sum_sdiff (subset_univ S)]
  congr 1
  · exact sum_congr rfl fun i h => by rw [bitProd,bitProd,prod_insert (mem_sdiff.mp h).2]
  exact sum_congr rfl fun i h => delete w S i h

theorem recurrence (x : ZMod n → Bool) (S : Finset (ZMod n)) :
    (2 * wt x - n) * signal x S =
    (∑ i ∈ univ \ S, signal x (insert i S)) + ∑ i ∈ S, signal x (S.erase i) := by
  unfold signal Anchor.total
  rw [mul_sum,sum_comm (s := univ \ S),sum_comm (s := S),← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  simpa only [place,wt_step] using frame (place x u) S

theorem between (same : wt x = wt y) (ub : wt x ≠ wt (flip x))
    (up : level (m+2) x y) (low : level m x y) : level (m+1) x y := by
  intro S hS
  have nz : 2 * wt x - n ≠ 0 := by rw [wt_flip] at ub; intro h; apply ub; linarith
  apply mul_left_cancel₀ nz
  rw [recurrence,same,recurrence]
  congr 1
  · exact sum_congr rfl fun i h => up _ (by rw [card_insert_of_notMem (mem_sdiff.mp h).2,hS])
  exact sum_congr rfl fun i h => low _ (by rw [card_erase_of_mem h,hS];omega)

theorem below (same : wt x = wt y) (small : 2*m < n)
    (up : level (m+2) x y) (mid : level (m+1) x y) : level m x y := by
  intro T hT
  apply sub_eq_zero.mp
  refine TopDegree.inject_up (fun S => signal x S - signal y S) (by rwa [ZMod.card]) ?_ T hT
  intro S hS
  have e := recurrence x S
  have lhs : (∑ i ∈ univ \ S, signal x (insert i S)) =
      ∑ i ∈ univ \ S, signal y (insert i S) :=
    sum_congr rfl fun i h => up _ (by rw [card_insert_of_notMem (mem_sdiff.mp h).2,hS])
  rw [same,mid S hS,recurrence,lhs] at e
  rw [sum_sub_distrib,sub_eq_zero]
  exact (add_left_cancel e).symm

omit [NeZero n] in
private theorem reduce (L : List (ZMod n)) :
    ∃ S : Finset (ZMod n), S.card ≤ L.length ∧ product L = bitProd S := by
  induction L with
  | nil => exact ⟨∅,by simp,by funext w; simp [nil_prod,bitProd]⟩
  | cons i L ih =>
    obtain ⟨S,le,e⟩ := ih
    by_cases h : i ∈ S
    · refine ⟨S.erase i,by rw [card_erase_of_mem h,List.length_cons];omega,?_⟩
      funext w
      rw [cons_prod,e,delete w S i h]
    refine ⟨insert i S,by rw [card_insert_of_notMem h,List.length_cons];omega,?_⟩
    funext w
    rw [cons_prod,e,bitProd,bitProd,prod_insert h]


private theorem expanded_totals
    (all : ∀ i, i ≤ m → level i x y)
    {f : Scalar n} (h : Expansion m f) :
    Anchor.total f x = Anchor.total f y := by
  induction h with
  | term c L le =>
    obtain ⟨S,h,e⟩ := reduce L
    have a := all S.card (h.trans le) S rfl
    unfold signal at a
    rw [e]
    simp only [Anchor.total, ← mul_sum] at a ⊢
    rw [a]
  | add _ _ a b =>
    simp only [Anchor.total, sum_add_distrib] at a b ⊢
    rw [a, b]
  | sub _ _ a b =>
    simp only [Anchor.total, sum_sub_distrib] at a b ⊢
    rw [a, b]

/-- The reverse implication uses signed totals of all degrees. -/
theorem scans_of_levels
    (all : ∀ i, i ≤ m → level i x y) :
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


theorem down (same : wt x = wt y) (small : 2*(m-1) < n)
    (up : level (m+1) x y) (mid : level m x y) : ∀ j, j ≤ m+1 → level j x y := by
  induction m with
  | zero =>
    intro j hj
    interval_cases j
    · exact mid
    exact up
  | succ m ih =>
    have low := below same (m := m) (by omega) up mid
    intro j hj
    by_cases e : j = m+2
    · exact e.symm ▸ up
    exact ih (by omega) mid low j (by omega)

/-- At two consecutive even levels, no repetitions are required.
The common fixed weight must differ from its complement. -/
theorem two_levels (same : wt x = wt y) (ub : wt x ≠ wt (flip x))
    (small : 2*m < n) (up : level (m+2) x y) (low : level m x y) :
    scans (m+2) x = scans (m+2) y :=
  scans_of_levels (down same (by omega) up (between same ub up low))

theorem flip_level (ev : Even m) (h : level m x y) : level m x (flip y) := by
  intro S hS
  rw [h S hS]
  apply sum_congr rfl
  intro u _
  have e (i : ZMod n) : spin (place (flip y) u i) = (-1:ℝ) * spin (place y u i) := by
    change spin (!(place y u i)) = _
    cases a : place y u i <;> norm_num [spin]
  simp only [bitProd,e,prod_mul_distrib,prod_const,hS,ev.neg_one_pow,one_mul]

/-- A distinct-site version of the scanner with two-site calibration. -/
theorem scanner {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}
    (hp : Odd p) (ev : Even m) (small : 2*m < p)
    (two : movingCounts 2 v = movingCounts 2 w)
    (up : level (m+2) v w) (low : level m v w) : scans (m+2) v = scans (m+2) w := by
  rw [no_zero_step (by decide),no_zero_step (by decide),one_arity (by decide) (by decide)] at two
  rcases wt_layer two.symm with e|e
  · exact two_levels e (no_tie hp _) small up low
  have eq := two_levels e (no_tie hp _) small (flip_level (ev.add (by decide)) up) (flip_level ev low)
  exact eq.trans (view_eq (complement w) _)

theorem twelve_distinct {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}
    (big : 20 < p)
    (two : movingCounts 2 v = movingCounts 2 w)
    (ten : ∀ S : Finset (ZMod p), S.card = 10 → negatives v S = negatives w S)
    (top : ∀ S : Finset (ZMod p), S.card = 12 → negatives v S = negatives w S) :
    v ∈ views w := by
  have hp : Odd p := Nat.odd_iff.mpr ((Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega))
  exact (cutoff.mp (twelve p)) v w
    (scanner hp (by decide : Even 10) big two ((level_iff _).mpr top) ((level_iff _).mpr ten))

assert_kernel_only physical
assert_kernel_only recurrence
assert_kernel_only two_levels
assert_kernel_only scanner
assert_kernel_only twelve_distinct
#print axioms twelve_distinct
end
end TetraStereo.Four.Distinct
