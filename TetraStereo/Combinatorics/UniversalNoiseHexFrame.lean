import TetraStereo.Combinatorics.UniversalNoiseHexVectors

/-!
# Two algebraic equations for every noncentral ideal six-cycle

If the three midpoints coincide, all opposite squared distances agree.
Otherwise the half-diagonals have a common normal so their Gram determinant
vanishes. For q > 1, the three midpoints are collinear, giving a second
equation by vanishing of the squared area of the midpoint triangle.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {q : ℝ} {m u : Fin 3 → V}

theorem Frame.central (h : Frame q m u) (flat : ∀ i j, m i = m j) :
    ∀ i, d u i = q+1 := by
  have eq (i j : Fin 3) (ne : i ≠ j) : d u i + d u j = 2*(q+1) := by
    have g := h.mid_sq i j ne
    rw [flat i j,sub_self,norm_zero] at g
    linarith only [g]
  intro i
  have a : d u 0 = q+1 := by
    linarith only [eq 0 1 (by decide),eq 1 2 (by decide),eq 2 0 (by decide)]
  by_cases e : i = 0
  · exact e.symm ▸ a
  linarith only [a,eq i 0 e]

theorem Frame.normal (h : Frame q m u) {i j : Fin 3} (ne : m i ≠ m j) :
    det (u 0) (u 1) (u 2) = 0 := by
  by_contra pos
  have test (v w : V) : det (m i-m j) v w = 0 := by
    apply (mul_eq_zero.mp (show det (u 0) (u 1) (u 2) * det (m i-m j) v w = 0 from ?_)).resolve_left pos
    rw [HexagonOrbit.mixed_gram,h.perpendicular,h.perpendicular,h.perpendicular]
    ring
  apply sub_ne_zero.mpr ne
  ext k
  fin_cases k
  · simpa [det] using test !₂[0,1,0] !₂[0,0,1]
  · simpa [det] using test !₂[0,0,1] !₂[1,0,0]
  · simpa [det] using test !₂[1,0,0] !₂[0,1,0]

theorem Frame.product (h : Frame q m u) {i j : Fin 3} (ne : m i ≠ m j) :
    d u 0 * d u 1 * d u 2 - (q-1)^2*(d u 0+d u 1+d u 2) - 2*(q-1)^3 = 0 := by
  have g := HexagonOrbit.mixed_gram (u 0) (u 1) (u 2) (u 0) (u 1) (u 2)
  rw [h.normal ne,h.dot 0 1 (by decide),h.dot 0 2 (by decide),h.dot 1 0 (by decide),
    h.dot 1 2 (by decide),h.dot 2 0 (by decide),h.dot 2 1 (by decide)] at g
  simp only [real_inner_self_eq_norm_sq] at g
  unfold d
  linear_combination -64*g

theorem Frame.area (h : Frame q m u) (lo : 1 < q) :
    let x := 2*(q+1)-d u 1-d u 2
    let y := 2*(q+1)-d u 2-d u 0
    let z := 2*(q+1)-d u 0-d u 1
    2*(x*y+y*z+z*x) = x^2+y^2+z^2 := by
  dsimp only
  rw [← h.mid_sq 1 2 (by decide),← h.mid_sq 2 0 (by decide),← h.mid_sq 0 1 (by decide),
    norm_sub_rev (m 2) (m 0),show m 1 - m 2 = (m 0 - m 2) - (m 0 - m 1) by module,
    norm_sub_sq_real]
  have z := cp_norm (m 0 - m 2) (m 0 - m 1)
  rw [h.cross_zero lo,norm_zero] at z
  linear_combination -64*z

theorem Frame.split (h : Frame q m u) (lo : 1 < q) :
    (∀ i, d u i = q+1) ∨
    (let a := d u 0
     let b := d u 1
     let c := d u 2
     let x := 2*(q+1)-b-c
     let y := 2*(q+1)-c-a
     let z := 2*(q+1)-a-b
     a*b*c-(q-1)^2*(a+b+c)-2*(q-1)^3=0 ∧ 2*(x*y+y*z+z*x)=x^2+y^2+z^2) := by
  by_cases flat : ∀ i j, m i = m j
  · exact .inl (h.central flat)
  push Not at flat
  obtain ⟨i,j,e⟩ := flat
  exact .inr ⟨h.product e,h.area lo⟩

assert_kernel_only Frame.central
assert_kernel_only Frame.normal
assert_kernel_only Frame.product
assert_kernel_only Frame.area
assert_kernel_only Frame.split
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
