import TetraStereo.Combinatorics.UniversalHingeCircleProbe

/-! # Placing a strict triangle while avoiding forbidden planes

A plane can contain the whole intersection circle only if its normal is
parallel to the axis and the circle center lies in the plane. This special
case matters for a plane through a right-angle vertex. Prescribing one
open half of the circle costs no extra candidates. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

theorem circle_avoid (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    (bad : List (V × V)) (valid : ∀ q ∈ bad, admissiblePlane a b r s q) :
    ∃ x : V, ‖x-a‖ = r ∧ ‖x-b‖ = s ∧ ∀ q ∈ bad, ⟪q.1,x-q.2⟫_ℝ ≠ 0 := by
  obtain ⟨F⟩ := circleFrame_exists (b-a) (sub_ne_zero.mpr ab.symm)
  obtain ⟨k,_,avoid⟩ := circle_avoid_bounded F (height_spec hr hs ab h1 h2 h3).1 bad valid
  have h := circlePoint_spec hr hs ab h1 h2 h3 F (k+1)
  exact ⟨_,h.1,h.2,avoid⟩

theorem admissible_of_pole {a b : V} {r s : ℝ} {q : V × V} (ab : a ≠ b)
    (left : s^2 ≠ r^2 + ‖a-b‖^2) (right : r^2 ≠ s^2 + ‖a-b‖^2)
    (nz : q.1 ≠ 0) (through : q.2 = a ∨ q.2 = b) : admissiblePlane a b r s q := by
  refine ⟨nz,or_iff_not_imp_right.mpr ?_⟩
  intro par
  obtain ⟨u,hu⟩ := not_not.mp par
  have un : u ≠ 0 := fun e => nz (by rw [hu,e,zero_smul])
  have dn : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ab.symm)
  have value : fraction a b r s * ‖b-a‖^2 = (r^2+‖b-a‖^2-s^2)/2 := by
    unfold fraction
    field_simp
  rw [norm_sub_rev a b] at left right
  rw [hu,real_inner_smul_left]
  apply mul_ne_zero un
  rcases through with e|e
  · rw [e,center,add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    intro h
    exact left (by linarith)
  rw [e,show center a b r s - b = (fraction a b r s-1) • (b-a) from by
    unfold center; module,real_inner_smul_right,real_inner_self_eq_norm_sq]
  intro h
  exact right (by linarith)

theorem circle_avoid_poles (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    (bad : List (V × V))
    (left : s^2 ≠ r^2 + ‖a-b‖^2) (right : r^2 ≠ s^2 + ‖a-b‖^2)
    (valid : ∀ q ∈ bad, q.1 ≠ 0 ∧ (q.2 = a ∨ q.2 = b)) :
    ∃ x : V, ‖x-a‖ = r ∧ ‖x-b‖ = s ∧ ∀ q ∈ bad, ⟪q.1,x-q.2⟫_ℝ ≠ 0 :=
  circle_avoid a b r s hr hs ab h1 h2 h3 bad fun q hq =>
    admissible_of_pole ab left right (valid q hq).1 (valid q hq).2

theorem circle_avoid_signed_bounded (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    (bad : List (V × V)) (valid : ∀ q ∈ bad, admissiblePlane a b r s q)
    (n : V) (hn : n ≠ 0) (ort : ⟪n,b-a⟫_ℝ = 0) :
    ∃ (F : CircleFrame (b-a)) (k : ℕ), k ≤ 2 * bad.length ∧
      let x := circlePoint a b r s F (k+1)
      ‖x-a‖ = r ∧ ‖x-b‖ = s ∧ (∀ q ∈ bad, ⟪q.1,x-q.2⟫_ℝ ≠ 0) ∧ 0 < ⟪n,x-a⟫_ℝ := by
  obtain ⟨F,u,v⟩ := circleFrame_aligned (b-a) n (sub_ne_zero.mpr ab.symm) hn ort
  have hh := (height_spec hr hs ab h1 h2 h3).1
  obtain ⟨k,hk,avoid⟩ := circle_avoid_bounded F hh bad valid
  let t := (k:ℝ)+1
  have tpos : 0 < t := by unfold t; positivity
  have g := circlePoint_spec hr hs ab h1 h2 h3 F t
  refine ⟨F,k,hk,g.1,g.2,avoid,?_⟩
  change 0 < ⟪n,circlePoint a b r s F t-a⟫_ℝ
  rw [circlePoint,add_sub_right_comm,center,add_sub_cancel_left,inner_add_right,
    real_inner_smul_right,ort,real_inner_smul_right,CircleFrame.turn,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,u,mul_zero,mul_zero,zero_add,zero_add]
  positivity

theorem circle_avoid_signed (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    (bad : List (V × V)) (valid : ∀ q ∈ bad, admissiblePlane a b r s q)
    (n : V) (hn : n ≠ 0) (ort : ⟪n,b-a⟫_ℝ = 0) :
    ∃ x : V, ‖x-a‖ = r ∧ ‖x-b‖ = s ∧ (∀ q ∈ bad, ⟪q.1,x-q.2⟫_ℝ ≠ 0) ∧
      0 < ⟪n,x-a⟫_ℝ := by
  obtain ⟨F,k,_,ok⟩ := circle_avoid_signed_bounded a b r s hr hs ab h1 h2 h3 bad valid n hn ort
  exact ⟨_,ok⟩

assert_kernel_only circle_avoid
assert_kernel_only admissible_of_pole
assert_kernel_only circle_avoid_poles
assert_kernel_only circle_avoid_signed_bounded
assert_kernel_only circle_avoid_signed
end
end TetraStereo.Combinatorics.Universal.Hinge
