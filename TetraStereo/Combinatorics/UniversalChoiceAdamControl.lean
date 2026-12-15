import TetraStereo.Combinatorics.UniversalChoiceAdamStereo

/-!
# Positive control for the interval exclusion

A concrete injective placement in three dimensions meets all thirty
initial requests. Integer squared distances certify its scaled coordinates.
The thirty-first request alone changes the solver verdict.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Adam.Fixture

open HexagonStrip UniversalStereo
open scoped InnerProductSpace

def lattice : Site → ℤ × ℤ × ℤ :=
  ![(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1),
    (2,0,0),(0,2,0),(0,0,2),(0,0,-2),(0,-2,0),(-2,0,0)]

def sq (i j : Site) : ℤ :=
  ((lattice i).1 - (lattice j).1)^2 +
  ((lattice i).2.1 - (lattice j).2.1)^2 + ((lattice i).2.2 - (lattice j).2.2)^2

noncomputable def placement (i : Site) : V :=
  Real.sqrt (1/3) • !₂[((lattice i).1:ℝ),((lattice i).2.1:ℝ),((lattice i).2.2:ℝ)]

theorem square_distance (i j : Site) :
    ‖placement i - placement j‖^2 = (sq i j:ℝ) / 3 := by
  rw [placement,placement,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num),EuclideanSpace.norm_sq_eq]
  norm_num [Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,sq]
  ring

private theorem separated : ∀ i j : Site, sq i j = 0 → i = j := by decide +kernel

theorem injective : Function.Injective placement := by
  intro i j he
  have z := square_distance i j
  rw [he,sub_self,norm_zero] at z
  have h : (sq i j:ℝ) = 0 := by linarith
  exact separated i j (by exact_mod_cast h)

private theorem length_ok (i j : Site) (h : sq i j = 3) :
    Constraint.Holds placement (.bond i j lengthBand) := by
  have h' := square_distance i j
  rw [h] at h'
  norm_num only at h'
  have e : ‖placement i - placement j‖ = 1 := by
    nlinarith only [h',norm_nonneg (placement i - placement j)]
  norm_num [Constraint.Holds,lengthBand,Band.closed,Band.contains,e]

private theorem dot_ok (i j k : Site)
    (h : sq i j = 3 ∧ sq k j = 3 ∧ sq i k = 8) :
    Constraint.Holds placement (.dot i j k dotBand) := by
  have a := square_distance i j
  have b := square_distance k j
  have c := square_distance i k
  rw [h.1] at a
  rw [h.2.1] at b
  rw [h.2.2] at c
  norm_num only at a b c
  have e : ⟪placement i - placement j,placement k - placement j⟫_ℝ = -1/3 := by
    linarith only [angle_span (placement j) (placement i) (placement k),a,b,c]
  norm_num [Constraint.Holds,dotBand,Band.closed,Band.contains,e]

theorem feasible : Realizes base placement := by
  refine ⟨injective,?_⟩
  simp only [base,links,stars,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true]
  repeat' first | apply length_ok; decide +kernel | apply dot_ok; decide +kernel | apply And.intro

theorem accepted : solve (List.finRange 10) base = true :=
  (solve_iff _ _ (fun i => List.mem_finRange i)).mpr ⟨placement,feasible⟩

theorem control : solve (List.finRange 10) base = true ∧
    solve (List.finRange 10) blocked = false := ⟨accepted,rejected⟩

assert_kernel_only square_distance
assert_kernel_only injective
assert_kernel_only feasible
assert_kernel_only accepted
assert_kernel_only control

end TetraStereo.Combinatorics.Universal.Choice.Adam.Fixture
