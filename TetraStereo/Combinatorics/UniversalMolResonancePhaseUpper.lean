import TetraStereo.Combinatorics.UniversalMolResonancePhaseMatrices
import TetraStereo.Combinatorics.UniversalMolResonancePhaseRayleigh

/-!
# Three upper bounds for the lowest triplet

The four-dimensional block acts in orthogonal coordinates of unequal
lengths. Its trial quotients use the diagonal metric (180, 288, 72, 8).
This metric makes the action symmetric for all three couplings.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

noncomputable section

private def weights : Fin 4 → ℝ := ![180,288,72,8]

private def action7 (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (x * (cx 7 i j : ℝ) + y * (cy 7 i j : ℝ) + z * (cz 7 i j : ℝ)) / 36

set_option maxHeartbeats 1500000 in
private theorem bound7 (x y z : ℝ) (v : Fin 4 → ℝ) (nz : v ≠ 0) :
    ∃ E, low x y z 1 ≤ E ∧ E * (∑ i, weights i * v i ^ 2) ≤
      ∑ i, weights i * v i * ∑ j, action7 x y z i j * v j := by
  have hp : ∀ i, 0 < weights i := by
    intro i
    fin_cases i <;> norm_num [weights]
  have hs : ∀ i j, weights i * action7 x y z i j = weights j * action7 x y z j i := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [weights,action7,cx,cy,cz] <;> ring
  obtain ⟨E,mode,bound⟩ := trial (action7 x y z) weights v hp hs nz
  exact ⟨E,(bottom_isLeast (matrices x y z) 1).2 ⟨7,rfl,mode⟩,bound⟩

theorem upperA (x y z : ℝ) : low x y z 1 ≤ (3*x-33*y-33*z)/32 := by
  have nz : (![2,1,-1,-21] : Fin 4 → ℝ) ≠ 0 := by
    intro h
    have con := congrFun h 0
    norm_num at con
  obtain ⟨E,h,b⟩ := bound7 x y z _ nz
  apply h.trans
  norm_num [Fin.sum_univ_succ,weights,action7,cx,cy,cz] at b
  linarith only [b]

theorem upperB (x y z : ℝ) : low x y z 1 ≤ -10*x/7 + y/2 - z := by
  have nz : (![2,-1,-7,0] : Fin 4 → ℝ) ≠ 0 := by
    intro h
    have con := congrFun h 0
    norm_num at con
  obtain ⟨E,h,b⟩ := bound7 x y z _ nz
  apply h.trans
  norm_num [Fin.sum_univ_succ,weights,action7,cx,cy,cz] at b
  linarith only [b]

theorem upperC (x y z : ℝ) : low x y z 1 ≤ x + y/2 - 11*z/6 := by
  have nz : (![1,0,0,0] : Fin 4 → ℝ) ≠ 0 := by
    intro h
    have con := congrFun h 0
    norm_num at con
  obtain ⟨E,h,b⟩ := bound7 x y z _ nz
  apply h.trans
  norm_num [Fin.sum_univ_succ,weights,action7,cx,cy,cz] at b
  linarith only [b]

assert_kernel_only upperA
assert_kernel_only upperB
assert_kernel_only upperC

end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
