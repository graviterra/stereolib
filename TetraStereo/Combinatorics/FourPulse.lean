import TetraStereo.Combinatorics.FourBase

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {z : Grid p q}

theorem cross_nonneg (hz : Legal z) (i : Fin p) : 0 ≤ splitMass z i := by
  apply sub_nonneg.mpr
  unfold row
  rw [sq,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := z i)
    (fun a _ => (hz i a).1) (mem_univ j)) (hz i j).1

theorem cross_lower (hz : Legal z) (i : Fin p) :
    row z i * (row z i - 1) ≤ splitMass z i := by
  have h : ∑ j, z i j ^ 2 ≤ row z i := sum_le_sum fun j _ =>
    by nlinarith [(hz i j).1,(hz i j).2]
  unfold splitMass
  linarith

theorem cross_upper (z : Grid p q) (i : Fin p) (j : Fin q) :
    splitMass z i ≤ 2 * row z i * (row z i - z i j) := by
  have h : z i j ^ 2 ≤ ∑ k, z i k ^ 2 :=
    single_le_sum (f := fun k => z i k ^ 2) (fun k _ => sq_nonneg _) (mem_univ j)
  unfold splitMass
  nlinarith [sq_nonneg (row z i - z i j)]

theorem level_le (hz : Legal z) (j : Fin p) (top : ∀ k, row z k ≤ row z j) :
    level z ≤ row z j := by
  have h : 0 ≤ den z :=
    sum_nonneg fun i _ => mul_nonneg (hz.pos i) (cross_nonneg hz i)
  rcases h.eq_or_lt with e|a
  · rw [level,← e,div_zero]
    exact hz.pos _
  apply (div_le_iff₀ a).mpr
  unfold num den
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right (top i) (mul_nonneg (hz.pos i) (cross_nonneg hz i))

theorem outside (hz : Legal z) (i : Fin p) (j : Fin q) :
    0 ≤ row z i - z i j :=
  sub_nonneg.mpr (single_le_sum (f := z i) (fun k _ => (hz i k).1) (mem_univ j))

private theorem otherRow (hz : Legal z) (i : Fin p) (j : Fin q) (a b : ℝ)
    (small : row z i ≤ b-1) :
    (a-row z i)*(row z i * splitMass z i) ≤
      a^2 / 2 * (b-1) * (row z i-z i j) := by
  have hx := hz.pos i
  have ht := outside hz i j
  have C := cross_nonneg hz i
  calc
    _ = ((a-row z i)*row z i)*splitMass z i := by ring
    _ ≤ a^2/4 * splitMass z i := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (a - 2 * row z i)]) C
    _ ≤ a^2/4 * (2 * (b-1) * (row z i - z i j)) :=
      mul_le_mul_of_nonneg_left ((cross_upper z i j).trans
        (mul_le_mul_of_nonneg_right (by linarith) ht)) (by positivity)
    _ = _ := by ring

/-- A strict pulse forces a quantitative one-sided bound on the pooled score. -/
theorem pulse_bound (hz : Legal z) (i : Fin p) (j : Fin q) {a b : ℝ}
    (ha : 1 < a) (hb : 1 < b) (bal : a+b = mass z + 1) (hit : a < row z i) :
    2*score z a < (b-1)*(b-row (tr z) j) ∧ row (tr z) j < b := by
  let S := univ.erase i
  have rest (f : Fin p → ℝ) : (∑ k ∈ S, f k) + f i = ∑ k, f k :=
    sum_erase_add _ _ (mem_univ _)
  have small : ∑ k ∈ S, row z k < b-1 := by
    have t : (∑ k ∈ S, row z k) + row z i = mass z := rest _
    linarith
  have rem : ∑ k ∈ S, (row z k - z k j) < b-row (tr z) j := by
    rw [sum_sub_distrib]
    have t : (∑ k ∈ S, z k j) + z i j = row (tr z) j := rest (fun k => z k j)
    linarith [(hz i j).2]
  have gt : 0 < b-row (tr z) j :=
    lt_of_le_of_lt (sum_nonneg fun k _ => outside hz k j) rem
  refine ⟨?_,by linarith⟩
  have ha0 : 0 < a := by linarith
  have denlo : a^2 * (a-1) ≤ den z := by
    calc
      _ ≤ row z i ^2 * (row z i-1) :=
        mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
      _ ≤ row z i * splitMass z i := by
        rw [sq,mul_assoc]
        exact mul_le_mul_of_nonneg_left (cross_lower hz i) (hz.pos _)
      _ ≤ _ := single_le_sum (f := fun k => row z k * splitMass z k)
        (fun k _ => mul_nonneg (hz.pos k) (cross_nonneg hz k)) (mem_univ i)
  have denpos : 0 < den z :=
    lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) denlo
  let g := fun k => (a-row z k)*(row z k*splitMass z k)
  have est : a * den z - num z < a^2/2 * (b-1) * (b-row (tr z) j) := by
    have eq : a * den z - num z = ∑ k, g k := by
      rw [den,num,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by dsimp [g]; ring
    have gi : g i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_nonneg (hz.pos i) (cross_nonneg hz i))
    rw [eq,← rest g]
    refine lt_of_le_of_lt (add_le_of_nonpos_right gi) ?_
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left rem
      (show 0 < a^2/2*(b-1) by exact mul_pos (by positivity) (by linarith)))
    rw [mul_sum]
    exact sum_le_sum fun k hk => otherRow hz k j a b
      ((single_le_sum (f := row z) (fun r _ => hz.pos r) hk).trans small.le)
  rw [score,level,show a - num z / den z = (a*den z-num z)/den z by field_simp]
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ denpos]
  have h1 := mul_lt_mul_of_pos_left est (show 0 < a-1 by linarith)
  have h2 := mul_le_mul_of_nonneg_right denlo
    (mul_nonneg (show 0 ≤ b-1 by linarith) gt.le)
  linarith only [h1,h2]

theorem pulse_strict (hz : Legal z) (i : Fin p) {a b : ℝ}
    (ha : 1 < a) (hb : 1 < b) (bal : a+b = mass z + 1) (hit : a < row z i)
    (hq : 0 < q) : score z a < score (tr z) b := by
  obtain ⟨j,_,top⟩ := exists_max_image univ (row (tr z))
    ⟨⟨0,hq⟩,mem_univ _⟩
  obtain ⟨h,s⟩ := pulse_bound hz i j ha hb bal hit
  have g := level_le hz.tr' j (fun k => top k (mem_univ _))
  unfold score at *
  nlinarith only [h, mul_pos (sub_pos.mpr hb) (sub_pos.mpr s),
    mul_le_mul_of_nonneg_left g (sub_nonneg.mpr hb.le)]

end
end TetraStereo.Four
