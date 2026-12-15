import TetraStereo.Combinatorics.UniversalHingeCircleOpen

/-! # Exact elimination of a strict hinge with forbidden planes

One obstruction suffices for infeasibility. If any finite list covers
the circle, one member contains the entire circle. With any prescribed
frame, testing the first 2m+1 positive integral parameters decides the
same existence question for m exclusions. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

theorem admissible_of_witness (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    {x : V} (hx : ‖x-a‖ = r) (hy : ‖x-b‖ = s)
    {q : V × V} (avoid : ⟪q.1,x-q.2⟫_ℝ ≠ 0) : admissiblePlane a b r s q := by
  have ort := (circle_radial a b r s hr hs ab h1 h2 h3 hx hy).1
  refine ⟨fun e => avoid (by rw [e,inner_zero_left]),or_iff_not_imp_left.mpr ?_⟩
  rintro h ⟨t,ht⟩
  apply avoid
  rw [← sub_add_sub_cancel x (center a b r s) q.2,inner_add_right,not_not.mp h,
    add_zero,ht,real_inner_smul_left,ort,mul_zero]

theorem circle_avoid_iff (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    (bad : List (V × V)) :
    (∃ x : V, ‖x-a‖ = r ∧ ‖x-b‖ = s ∧ ∀ q ∈ bad, ⟪q.1,x-q.2⟫_ℝ ≠ 0) ↔
      ∀ q ∈ bad, admissiblePlane a b r s q := by
  refine ⟨?_,circle_avoid a b r s hr hs ab h1 h2 h3 bad⟩
  rintro ⟨x,hx,hy,p⟩ q hq
  exact admissible_of_witness a b r s hr hs ab h1 h2 h3 hx hy (p q hq)

theorem circle_search_iff (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    (bad : List (V × V)) (F : CircleFrame (b-a)) :
    (∃ x : V, ‖x-a‖ = r ∧ ‖x-b‖ = s ∧ ∀ q ∈ bad, ⟪q.1,x-q.2⟫_ℝ ≠ 0) ↔
      ∃ n : ℕ, n ≤ 2 * bad.length ∧
        ∀ q ∈ bad, ⟪q.1,circlePoint a b r s F (n+1)-q.2⟫_ℝ ≠ 0 := by
  constructor
  · intro e
    exact circle_avoid_bounded F (height_spec hr hs ab h1 h2 h3).1 bad
      ((circle_avoid_iff a b r s hr hs ab h1 h2 h3 bad).mp e)
  rintro ⟨n,_,h⟩
  obtain ⟨hx,hy⟩ := circlePoint_spec hr hs ab h1 h2 h3 F (n+1)
  exact ⟨_,hx,hy,h⟩

assert_kernel_only admissible_of_witness
assert_kernel_only circle_avoid_iff
assert_kernel_only circle_search_iff
end
end TetraStereo.Combinatorics.Universal.Hinge
