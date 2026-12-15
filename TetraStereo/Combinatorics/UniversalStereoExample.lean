import TetraStereo.Combinatorics.UniversalStereoDecide

/-!
# Two feasible requests which fail on a common four-site placement

The double bond has length 4/5, both ligand bonds length 1 and the
bends have cosine −3/5. The Z request and a strict ligand separation
above 12/5 each have a rational witness. In one placement, the Z
normal sign alone gives a strict upper bound of 132/25 on squared
separation, below the requested 144/25. This is a geometric example
in arbitrary units, not a fitted molecular model.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open HexagonStrip Universal UniversalCarbon
open scoped InnerProductSpace

namespace Example

abbrev Atom := Fin 4

def atoms := List.finRange 4
def shape : List (Constraint Atom) :=
  [.bond 2 1 (.exactly (4/5)), .bond 0 1 (.exactly 1), .bond 3 2 (.exactly 1),
   .dot 2 1 0 (.exactly (-12/25)), .dot 1 2 3 (.exactly (-12/25)),
   .bend 0 1 2 (.exactly (-3/5)), .disjoint 0 1 2 3]

def cis : Constraint Atom := .alkene 0 1 2 3 .Z
def gap : Constraint Atom := .nonbond 0 3 (.above (12/5))

def witness (z : Bool) (a : Coord Atom) : ℚ :=
  (![![-3/5,4/5,0],![0,0,0],![4/5,0,0],![7/5,if z then 4/5 else -4/5,0]]
    : Fin 4 → Fin 3 → ℚ) a.1 a.2

theorem rational_witnesses :
    check atoms (cis::shape) (witness true) = true ∧
    check atoms (gap::.alkene 0 1 2 3 .E::shape) (witness false) = true := by
  decide +kernel

private theorem dot_normals (u v w : V) :
    ⟪cp u v,cp u w⟫_ℝ = ‖u‖^2 * ⟪v,w⟫_ℝ - ⟪u,v⟫_ℝ * ⟪u,w⟫_ℝ := by
  simp [cp,PiLp.inner_apply,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  ring

theorem incompatible (p : Atom → V) : ¬ Realizes (cis::gap::shape) p := by
  rintro ⟨_,h⟩
  simp only [shape,List.forall_mem_cons] at h
  obtain ⟨hz,hg,hu,hv,hw,huv,huw,_⟩ := h
  simp only [cis,Constraint.Holds,alkene_iff,Geometry.sense,Sense.accepts] at hz
  norm_num [gap,Constraint.Holds] at hg hu hv hw huv huw
  have hp := hz.2
  rw [dot_normals,hu,huv] at hp
  rw [← neg_sub,inner_neg_left] at huw
  let u := p 2 - p 1
  let v := p 0 - p 1
  let w := p 3 - p 2
  have he : ‖p 0 - p 3‖^2 =
      ‖v‖^2 + (‖u‖^2 + ‖w‖^2 + 2 * ⟪u,w⟫_ℝ) - 2 * (⟪u,v⟫_ℝ + ⟪v,w⟫_ℝ) := by
    rw [show p 0 - p 3 = v - (u+w) by dsimp [u,v,w]; abel,
      norm_sub_sq_real,norm_add_sq_real,inner_add_right,real_inner_comm u v]
    ring
  dsimp [u,v,w] at he
  rw [hu,hv,hw,huv] at he
  have hs : (12/5:ℝ)^2 < ‖p 0 - p 3‖^2 := by
    rw [sq,sq]; exact mul_self_lt_mul_self (by norm_num) hg
  linarith only [hp,huw,he,hs]

theorem common_realization_failure :
    solve atoms (cis::shape) = true ∧ solve atoms (gap::shape) = true ∧
    solve atoms (cis::gap::shape) = false := by
  have all : ∀ i, i ∈ atoms := List.mem_finRange
  refine ⟨check_implies_solve _ _ _ all rational_witnesses.1,?_,
    (rejected_iff _ _ all).mpr incompatible⟩
  obtain ⟨p,h⟩ := (solve_iff _ _ all).mp
    (check_implies_solve _ _ _ all rational_witnesses.2)
  apply (solve_iff _ _ all).mpr
  obtain ⟨hi,hc⟩ := h
  simp only [List.forall_mem_cons] at hc
  exact ⟨p,hi,List.forall_mem_cons.mpr ⟨hc.1,hc.2.2⟩⟩

assert_kernel_only rational_witnesses
assert_kernel_only incompatible
assert_kernel_only common_realization_failure

end Example

end TetraStereo.Combinatorics.UniversalStereo
