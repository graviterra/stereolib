import TetraStereo.Combinatorics.UniversalAtlasDot
import TetraStereo.Combinatorics.UniversalDecide

/-!
# Exact closed-segment disjointness from squared distances

Represent the two directions u, v and the offset w by their inner
products with u, v and w. A proposed intersection leaves a residual
in their span. If all three inner products of the residual vanish,
then its squared norm vanishes. Thus the Gram columns preserve exactly
the same intersection parameters, even for dependent or zero vectors.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

open HexagonStrip HexagonCage Universal
open scoped InnerProductSpace

namespace Segment

noncomputable def column (u v w x : V) : V :=
  WithLp.toLp 2 fun i => ⟪![u,v,w] i,x⟫_ℝ

theorem column_eq (u v w : V) (s t : ℝ) :
    s • column u v w u = column u v w w + t • column u v w v ↔
      s • u = w + t • v := by
  constructor
  · intro eq
    let z := s • u - (w + t • v)
    have orth (i : Fin 3) : ⟪![u,v,w] i,z⟫_ℝ = 0 := by
      unfold z
      rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      exact sub_eq_zero.mpr (congrArg (fun x : V => x i) eq)
    have a : ⟪u,z⟫_ℝ = 0 := orth 0
    have b : ⟪v,z⟫_ℝ = 0 := orth 1
    have c : ⟪w,z⟫_ℝ = 0 := orth 2
    have zero : ⟪z,z⟫_ℝ = 0 := by
      change ⟪s • u - (w + t • v),z⟫_ℝ = 0
      rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,a,b,c]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp zero)
  intro eq
  ext i
  change s * ⟪![u,v,w] i,u⟫_ℝ = ⟪![u,v,w] i,w⟫_ℝ + t * ⟪![u,v,w] i,v⟫_ℝ
  rw [← real_inner_smul_right,eq,inner_add_right,real_inner_smul_right]

theorem column_meets (u v w : V) :
    meets (column u v w u) (column u v w v) (column u v w w) ↔ meets u v w := by
  simp only [meets,column_eq]

abbrev Slot := Fin 3 × Fin 3

def row (i : Fin 3) : Vec Slot := fun j => .var (i,j)

def test : Formula Slot := .not (contactTest (row 0) (row 1) (row 2))

variable {I : Type}

def entries (D : I → I → ℚ) (a b c d : I) (r : Slot) : ℚ :=
  let start := ![b,d,c]
  let stop := ![a,c,a]
  qdot D (start r.2) (stop r.2) (start r.1) (stop r.1)

theorem row_real {D : I → I → ℚ} {p : I → V}
    (h : ∀ i j, ‖p i-p j‖^2 = (D i j : ℝ)) (a b c d : I) (i : Fin 3) :
    Vec.realize (fun r => (entries D a b c d r : ℝ)) (row i) =
      column (p b-p a) (p d-p c) (p c-p a) (p (![b,d,c] i)-p (![a,c,a] i)) := by
  ext j
  change (qdot D (![b,d,c] j) (![a,c,a] j) (![b,d,c] i) (![a,c,a] i) : ℝ) = _
  rw [qdot_real h]
  fin_cases j <;> rfl

end Segment

variable {I : Type}

def separatedQ (D : I → I → ℚ) (a b c d : I) : Bool :=
  Segment.test.check (Segment.entries D a b c d)

theorem separatedQ_iff {D : I → I → ℚ} {p : I → V}
    (h : ∀ i j, ‖p i-p j‖^2 = (D i j : ℝ)) (a b c d : I) :
    separatedQ D a b c d = true ↔ Separated (p a) (p b) (p c) (p d) := by
  rw [separatedQ,Formula.check_iff,Segment.test,Formula.Holds,contactTest_iff,
    Segment.row_real h,Segment.row_real h,Segment.row_real h,separated_iff]
  exact not_congr (Segment.column_meets _ _ _)

assert_kernel_only Segment.column_eq
assert_kernel_only Segment.column_meets
assert_kernel_only Segment.row_real
assert_kernel_only separatedQ_iff

end TetraStereo.Combinatorics.UniversalStereo.Atlas
