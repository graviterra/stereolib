import TetraStereo.Combinatorics.UniversalShape
import TetraStereo.Combinatorics.UniversalEnergyTopology

/-!
# Compactness after removing translation

Controlling one squared distance per site to a fixed anchor suffices.
The other entries, including all oriented volumes, may be arbitrary
polynomials. The reference placement need not be anchored itself.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open HexagonStrip Universal Universal.Energy Set

variable {I : Type}

/-- A convenient polynomial upper bound without any square roots. -/
private theorem box_bound {z t d r : ℝ} (c : |z| ≤ t) (h : (d - t^2)^2 ≤ r) :
    |z| ≤ d + r + 2 := by
  have ht : t^2 ≤ d + r + 1 := by nlinarith only [h,sq_nonneg (d - t^2 + 1/2)]
  nlinarith only [ht,c,sq_nonneg (t - 1/2)]

theorem closed_anchor (a : I) : IsClosed {y : Coord I → ℝ | decode y a = 0} := by
  have eq : {y : Coord I → ℝ | decode y a = 0} =
      ⋂ k : Fin 3, {y : Coord I → ℝ | y (a,k) = 0} := by
    ext y
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro e k
      exact congrArg (fun z : V => z k) e
    intro e
    ext k
    exact e k
  rw [eq]
  exact isClosed_iInter fun k => isClosed_eq (continuous_apply (a,k)) continuous_const

theorem compact_radials (fs : List (Expr (Coord I))) (a : I)
    (radial : ∀ i, pairSquare i a ∈ fs) (x : Coord I → ℝ) (r : ℝ) :
    IsCompact {y | decode y a = 0 ∧ delta fs x y ≤ r} := by
  let B := fun c : Coord I => (pairSquare c.1 a).eval x + r + 2
  let box := fun c : Coord I => Icc (-(B c)) (B c)
  have hc : IsCompact (univ.pi box) := isCompact_univ_pi fun _ => isCompact_Icc
  have closed := (closed_anchor a).inter (isClosed_le (continuous_delta fs x)
    (continuous_const (y := r)))
  apply hc.of_isClosed_subset closed
  rintro y ⟨hy,bound⟩ ⟨i,k⟩ _
  have h := (term_le_delta fs x y _ (radial i)).trans bound
  rw [eval_pairSquare y,hy,sub_zero] at h
  have coord : |y (i,k)| ≤ ‖decode y i‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (decode y i) k
  exact abs_le.mp (box_bound coord h)

theorem compact_shape (atoms : List I) (full : ∀ i, i ∈ atoms) (a : I)
    (x : Coord I → ℝ) (r : ℝ) :
    IsCompact {y | decode y a = 0 ∧ delta (shape atoms) x y ≤ r} :=
  compact_radials (shape atoms) a (fun i => pairSquare_mem atoms full i a) x r

theorem compact_shape_restrict (atoms : List I) (full : ∀ i, i ∈ atoms) (a : I)
    (x : Coord I → ℝ) (r : ℝ) {A : (Coord I → ℝ) → Prop}
    (closed : IsClosed {y | A y}) (anchor : ∀ y, A y → decode y a = 0) :
    IsCompact {y | A y ∧ delta (shape atoms) x y ≤ r} := by
  apply (compact_shape atoms full a x r).of_isClosed_subset
  · exact closed.inter (isClosed_le (continuous_delta (shape atoms) x) continuous_const)
  exact fun y hy => ⟨anchor y hy.1,hy.2⟩

theorem delta_shape_zero (atoms : List I) (full : ∀ i, i ∈ atoms)
    (x y : Coord I → ℝ) :
    delta (shape atoms) x y = 0 ↔ HexagonCage.Proper (decode x) (decode y) := by
  rw [delta_eq_zero,shape_iff atoms full]

assert_kernel_only closed_anchor
assert_kernel_only compact_radials
assert_kernel_only compact_shape
assert_kernel_only compact_shape_restrict
assert_kernel_only delta_shape_zero

end TetraStereo.Combinatorics.UniversalStereo
