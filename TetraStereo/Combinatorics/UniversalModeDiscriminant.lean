import TetraStereo.Combinatorics.UniversalModeGap

/-! # A four-entry crossing criterion for every pair of translated chords

A vanishing squared distance in the orbit model forces its reflection
under (s,t) ↦ (1-t,1-s) to vanish as well. Taking their midpoint reduces
the closed square to a single interval. The scalar test uses no roots.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip Matrix
open scoped InnerProductSpace
noncomputable section

variable {I J : Type}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def quadratic (a b u s : ℝ) := a*(1-s)^2 + b*s^2 - 2*u*s*(1-s)

theorem discriminant {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ s ∈ Set.Icc (0:ℝ) 1, 0 < quadratic a b u s) ↔ u ≤ 0 ∨ u^2 < a*b := by
  constructor
  · intro h
    by_cases e : u ≤ 0
    · exact Or.inl e
    right
    have hu := lt_of_not_ge e
    have pos : 0 < a + u := by linarith
    have g := h (a/(a+u)) ⟨by positivity,(div_le_one pos).mpr (by linarith)⟩
    have z : (a+u)^2 * quadratic a b u (a/(a+u)) = a * (a*b-u^2) := by
      unfold quadratic
      field_simp
      ring
    have e' := mul_pos (pow_pos pos 2) g
    rw [z] at e'
    exact sub_pos.mp (pos_of_mul_pos_right e' ha.le)
  rintro (h|h) s ⟨hs,ht⟩
  · have e : 0 ≤ -2*u*s*(1-s) :=
      mul_nonneg (mul_nonneg (by nlinarith) hs) (by linarith)
    unfold quadratic
    by_cases z : s = 0
    · simpa [z] using ha
    have g := mul_pos hb (sq_pos_of_ne_zero z)
    linarith [mul_nonneg ha.le (sq_nonneg (1-s))]
  by_cases z : s = 0
  · simpa [quadratic,z] using ha
  have pos := mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero z)
  apply pos_of_mul_pos_right _ ha.le
  unfold quadratic
  linarith [sq_nonneg (a*(1-s)-u*s)]

variable [AddCommGroup I] {p : I → E} {d : I → ℝ}

theorem reflected_zero (h : Table d p) {i r k : I} {s t : ℝ}
    (e : offset p i r k s t = 0) :
    offset p i r k ((1+s-t)/2) (1-(1+s-t)/2) = 0 := by
  have z : ‖offset p i r k (1-t) (1-s)‖^2 = ‖offset p i r k s t‖^2 := by
    rw [offset_sq h,offset_sq h]
    unfold gap
    ring
  rw [e,norm_zero] at z
  have a : offset p i r k (1-t) (1-s) = 0 := by simpa using z
  rw [show offset p i r k ((1+s-t)/2) (1-(1+s-t)/2) =
    (1/2:ℝ) • (offset p i r k s t + offset p i r k (1-t) (1-s)) from by
      unfold offset atTime; module,e,a,add_zero,smul_zero]

theorem diagonal (h : Table d p) (i r k : I) (s : ℝ) :
    ‖offset p i r k s (1-s)‖^2 =
      quadratic (d (k+r)) (d (k-r)) (d r - d k) s := by
  rw [offset_sq h]
  unfold gap quadratic
  ring

theorem apart_iff (h : Table d p) (i r k : I) (ha : 0 < d (k+r)) (hb : 0 < d (k-r)) :
    apart p (spokes i r k) ↔ d r ≤ d k ∨ (d r-d k)^2 < d (k+r) * d (k-r) := by
  rw [← sub_nonpos,← discriminant ha hb]
  constructor
  · intro ok s hs
    rw [← diagonal h i]
    have ht : 1-s ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ok s (1-s) hs ht))) _
  intro pos s t hs ht eq
  have e : offset p i r k s t = 0 := sub_eq_zero.mpr eq
  have z := pos ((1+s-t)/2) ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  rw [← diagonal h i,reflected_zero h e,norm_zero] at z
  norm_num at z

assert_kernel_only discriminant
assert_kernel_only reflected_zero
assert_kernel_only diagonal
assert_kernel_only apart_iff
end
end TetraStereo.Combinatorics.Universal.Mode
