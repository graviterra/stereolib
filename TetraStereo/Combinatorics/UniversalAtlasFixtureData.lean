import TetraStereo.Combinatorics.UniversalAtlasWord

/-!
# Two tetrahedra on a common triangle

In the order A, B, C, X, Y the only unspecified squared distance is
u = XY². The two hands use the same ordered base ABC. Additional checks
record a unit bond, orthogonality, a right angle and a lower bound on XY.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Fixture
open HexagonStrip
open scoped InnerProductSpace

abbrev Label := Fin 5

def table {K : Type} [Semiring K] (u : K) : Label → Label → K :=
  ![![0,1,1,6,13], ![1,0,2,5,10], ![1,2,0,5,14], ![6,5,5,0,u], ![13,10,14,u,0]]

def D (u : ℚ) : Label → Label → ℚ := table u

def cs (s t : Sense) : List (Constraint Label) :=
  [.hand 0 1 2 3 s,.hand 0 1 2 4 t,.bond 0 1 (.exactly 1),
   .dot 1 0 2 (.exactly 0),.bend 1 0 2 (.exactly 0),.nonbond 3 4 (.above 1)]

theorem table_cast (u : ℚ) (i j : Label) : (D u i j : ℝ) = table (u:ℝ) i j := by
  fin_cases i <;> fin_cases j <;> norm_num [D,table]

private noncomputable def ip (u : ℝ) (i j : Label) := (table u i 0 + table u j 0 - table u i j)/2

private theorem gram_of_table {u : ℝ} {p : Label → V}
    (h : ∀ i j, ‖p i-p j‖^2 = table u i j) (i j : Label) :
    ⟪p i-p 0,p j-p 0⟫_ℝ = ip u i j := by
  have d := norm_sub_sq_real (p i-p 0) (p j-p 0)
  rw [sub_sub_sub_cancel_right,h,h,h] at d
  unfold ip
  linarith only [d]

private theorem product {u : ℝ} {p : Label → V}
    (h : ∀ i j, ‖p i-p j‖^2 = table u i j) (i j : Label) :
    volumeAt 0 p 1 2 i * volumeAt 0 p 1 2 j =
      ip u i j - ip u 1 j * ip u i 1 - ip u 2 j * ip u i 2 := by
  have a11 : ip u 1 1 = 1 := by
    change (1+1-0:ℝ)/2 = _
    norm_num
  have a12 : ip u 1 2 = 0 := by
    change (1+1-2:ℝ)/2 = _
    norm_num
  have a21 : ip u 2 1 = 0 := by
    change (1+1-2:ℝ)/2 = _
    norm_num
  have a22 : ip u 2 2 = 1 := by
    change (1+1-0:ℝ)/2 = _
    norm_num
  simp only [volumeAt,HexagonOrbit.mixed_gram,gram_of_table h,a11,a22,a12,a21]
  ring

/-- Oriented volumes are determinant values, equal to six times the
signed tetrahedral volumes. Their product varies affinely with XY². -/
theorem invariants {u : ℝ} {p : Label → V} (h : ∀ i j, ‖p i-p j‖^2 = table u i j) :
    (volumeAt 0 p 1 2 3)^2 = 4 ∧ (volumeAt 0 p 1 2 4)^2 = 9 ∧
    volumeAt 0 p 1 2 3 * volumeAt 0 p 1 2 4 = (15-u)/2 := by
  have a33 : ip u 3 3 = 6 := by
    change (6+6-0:ℝ)/2 = _
    norm_num
  have a44 : ip u 4 4 = 13 := by
    change (13+13-0:ℝ)/2 = _
    norm_num
  have a34 : ip u 3 4 = (19-u)/2 := by
    change (6+13-u:ℝ)/2 = _
    norm_num
  have a31 : ip u 3 1 = 1 := by
    change (6+1-5:ℝ)/2 = _
    norm_num
  have a32 : ip u 3 2 = 1 := by
    change (6+1-5:ℝ)/2 = _
    norm_num
  have a41 : ip u 4 1 = 2 := by
    change (13+1-10:ℝ)/2 = _
    norm_num
  have a42 : ip u 4 2 = 0 := by
    change (13+1-14:ℝ)/2 = _
    norm_num
  have a13 : ip u 1 3 = 1 := by
    change (1+6-5:ℝ)/2 = _
    norm_num
  have a23 : ip u 2 3 = 1 := by
    change (1+6-5:ℝ)/2 = _
    norm_num
  have a14 : ip u 1 4 = 2 := by
    change (1+13-10:ℝ)/2 = _
    norm_num
  have a24 : ip u 2 4 = 0 := by
    change (1+13-14:ℝ)/2 = _
    norm_num
  simp only [sq,product h,a33,a44,a34,a31,a32,a41,a42,a13,a23,a14,a24]
  norm_num
  ring

theorem possibilities {u : ℝ} {p : Label → V} (h : ∀ i j, ‖p i-p j‖^2 = table u i j) :
    u = 3 ∨ u = 27 := by
  obtain ⟨a,b,c⟩ := invariants h
  have eq : ((15-u)/2)^2 = (6:ℝ)^2 := by rw [← c,mul_pow,a,b]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with x | x
  · left; linarith only [x]
  right; linarith only [x]

theorem words :
    (wordM (D 3) (cs .positive .positive)).out = true ∧
    (wordM (D 3) (cs .positive .negative)).out = false ∧
    (wordM (D 27) (cs .positive .positive)).out = false ∧
    (wordM (D 27) (cs .positive .negative)).out = true := by
  decide +kernel

assert_kernel_only table_cast
assert_kernel_only invariants
assert_kernel_only possibilities
assert_kernel_only words
end TetraStereo.Combinatorics.UniversalStereo.Atlas.Fixture
