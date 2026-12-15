import TetraStereo.Combinatorics.HexagonCageTest

/-!
# A three-step path has no shorter return

The projection of its end-to-end vector on the central bond is 5/3.
This single inequality excludes triangles, quadrilaterals and pentagons
and gives a direct graph condition for reordering overlaps of six-rings.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip
open scoped InnerProductSpace

variable {I : Type} {G : I → I → Prop} {p : I → V} {hands : List (Hand I)}

/-- No loops. A three-step non-backtracking walk has distinct endpoints,
no edge between them and no common neighbour. -/
structure Girth (G : I → I → Prop) : Prop where
  loop : ∀ i, ¬ G i i
  path : ∀ {x a u c}, G x a → G a u → G u c → x ≠ u → a ≠ c →
    x ≠ c ∧ ¬ G x c ∧ ∀ {y}, G y x → ¬ G y c

private theorem three_span_aux {a b c : V} (ha : ‖a‖^2 = 1) (hb : ‖b‖^2 = 1)
    (hc : ‖c‖^2 = 1) (hab : ‖a+b‖^2 = 8/3) (hbc : ‖b+c‖^2 = 8/3) :
    25/9 ≤ ‖a+b+c‖^2 := by
  rw [norm_add_sq_real] at hab hbc
  have he : ⟪a+b+c,b⟫_ℝ = 5/3 := by
    rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm b c]
    linarith only [ha,hb,hc,hab,hbc]
  have hl := sq_nonneg ‖(a+b+c) - (5/3:ℝ) • b‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, he, hb] at hl
  linarith only [hl]

theorem Model.three_span (h : Model G hands p) (hs : ∀ {i j}, G i j → G j i)
    {x a u c : I} (hxa : G x a) (hau : G a u) (huc : G u c)
    (hxu : x ≠ u) (hac : a ≠ c) : 25/9 ≤ ‖p x - p c‖^2 := by
  have hl := three_span_aux (h.bond _ _ hxa) (h.bond _ _ hau) (h.bond _ _ huc)
    (by rw [sub_add_sub_cancel]; exact h.span _ _ _ (hs hxa) hau hxu)
    (by rw [sub_add_sub_cancel]; exact h.span _ _ _ (hs hau) huc hac)
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at hl

theorem Model.girth (h : Model G hands p) (hs : ∀ {i j}, G i j → G j i) : Girth G := by
  constructor
  · intro i hi
    have he := h.bond i i hi
    norm_num at he
  intro x a u c hxa hau huc hxu hac
  have hl := h.three_span hs hxa hau huc hxu hac
  have hn : x ≠ c := by
    intro he
    rw [he] at hl
    norm_num at hl
  refine ⟨hn,?_,?_⟩
  · intro hxc
    linarith only [hl, h.bond _ _ hxc]
  · intro y hyx hyc
    linarith only [hl, h.span _ _ _ hyx hyc hn]

assert_kernel_only Model.three_span
assert_kernel_only Model.girth

end TetraStereo.Combinatorics.HexagonCage
