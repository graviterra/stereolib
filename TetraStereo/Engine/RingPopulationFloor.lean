import TetraStereo.Engine.RingMomentBounds
import TetraStereo.Engine.RingProtonLong

/-!
# Two other proton moments require positive joint population

Use H1A--H8B and H2A--H3B. The relative allowance e concerns
the moments, not distances or measured cross-peak volumes.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingPopulationFloor

open RingDiolRelative RingProtonLong RingMomentBounds
open TetraStereo.Combinatorics.HexagonStrip (V det)
noncomputable section

def rate (d : ℝ) := 1 / d^6
def goodA (x : V) : Prop := det (ref 8 - x) (ref 1 - x) (ref 7 - x) < 0
def goodB (y : V) : Prop := det (ref 9 - y) (ref 0 - y) (ref 2 - y) < 0
def rA (x : V) := rate ‖x - ref 23‖
def rB (y : V) := rate ‖y - ref 15‖

theorem anti {d t : ℝ} (hd : 0 < d) (ht : d ≤ t) : rate t ≤ rate d :=
  one_div_le_one_div_of_le (pow_pos hd 6) (pow_le_pow_left₀ hd.le ht 6)

def limit (e : ℝ) : ℝ :=
  1 - ((1+e)*rate 2856680000 - rate 3087000000) / (rate 2603000000 - rate 3087000000)
    - ((1+e)*rate 2869780000 - rate 3083000000) / (rate 2562000000 - rate 3083000000)

theorem affine_floor (e : ℝ) (he : 0 ≤ e) :
    4037/10000 - 16485/10000 * e < limit e := by
  unfold limit rate
  norm_num
  linarith

theorem reference (e : ℝ) (he : 0 ≤ e) :
    (1+e)*rA (ref 12) ≤ (1+e)*rate 2856680000 ∧
    (1+e)*rB (ref 13) ≤ (1+e)*rate 2869780000 :=
  ⟨mul_le_mul_of_nonneg_left (anti (by norm_num) observed.1.le) (by linarith),
   mul_le_mul_of_nonneg_left (anti (by norm_num) observed.2.le) (by linarith)⟩

set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I]

open Classical in
theorem required (p : I → ℝ) (x y : I → V) (e : ℝ) (he : 0 ≤ e)
    (prob : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (ba : ∀ i, ‖x i - ref 0‖ ≤ ‖ref 12 - ref 0‖)
    (bb : ∀ i, ‖y i - ref 1‖ ≤ ‖ref 13 - ref 1‖)
    (pa : ∀ i, 0 < ‖x i - ref 23‖) (pb : ∀ i, 0 < ‖y i - ref 15‖)
    (ha : moment p (fun i => rA (x i)) ≤ (1+e)*rA (ref 12))
    (hb : moment p (fun i => rB (y i)) ≤ (1+e)*rB (ref 13)) :
    4037/10000 - 16485/10000 * e < mass p (fun i => goodA (x i) ∧ goodB (y i)) := by
  have wrongA (i : I) (h : ¬ goodA (x i)) : rate 2603000000 ≤ rA (x i) :=
    anti (pa i) (le_of_not_ge (fun z => h (first_long (x i) (ba i) z)))
  have wrongB (i : I) (h : ¬ goodB (y i)) : rate 2562000000 ≤ rB (y i) :=
    anti (pb i) (le_of_not_ge (fun z => h (second_long (y i) (bb i) z)))
  have lowA (i : I) : rate 3087000000 ≤ rA (x i) := anti (pa i) (first_max (x i) (ba i))
  have lowB (i : I) : rate 3083000000 ≤ rB (y i) := anti (pb i) (second_max (y i) (bb i))
  have gapA : rate 3087000000 < rate 2603000000 := by norm_num [rate]
  have gapB : rate 3083000000 < rate 2562000000 := by norm_num [rate]
  have h := joint p (fun i => rA (x i)) (fun i => rB (y i)) (fun i => goodA (x i))
    (fun i => goodB (y i)) prob total gapA lowA wrongA gapB lowB wrongB
  apply lt_of_lt_of_le (affine_floor e he)
  refine le_trans ?_ h
  unfold limit
  exact sub_le_sub (sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (ha.trans (reference e he).1) le_rfl) (sub_nonneg.mpr gapA.le)))
    (div_le_div_of_nonneg_right (sub_le_sub (hb.trans (reference e he).2) le_rfl)
      (sub_nonneg.mpr gapB.le))

assert_kernel_only anti
assert_kernel_only affine_floor
assert_kernel_only reference
assert_kernel_only required

end
end TetraStereo.Engine.RingPopulationFloor
