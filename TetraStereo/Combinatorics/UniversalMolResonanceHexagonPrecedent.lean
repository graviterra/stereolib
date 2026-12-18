import TetraStereo.Combinatorics.UniversalMolResonanceSingletAudit

/-!
# Identifying the loop difference with an earlier hexagon eigenvector

Deb and Ghosh, arXiv:1706.08787, pp. 17, 18, 21. Encode ↑ by true
and ↓ by false. Their two cyclic orbits enter Ψ₃₈ with opposite signs.
We omit the common factor 1/√12. Their edge weights are distance
classes on a hexagon, distinct from the three V₆ exchange parameters.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron

def seedOne : Config := ![true,true,false,false,true,false]
def seedTwo : Config := ![true,false,true,false,false,true]

def orbitAmp (seed s : Config) : ℤ :=
  ((List.finRange 6).map fun k =>
    if s = (fun i => seed (i - k)) then (1 : ℤ) else 0).sum

def psi38 (s : Config) := orbitAmp seedTwo s - orbitAmp seedOne s

set_option maxHeartbeats 2000000 in
theorem prior : psi38 = D := by
  funext s
  exact (show ∀ t, psi38 t = D t by decide +kernel) s

theorem diameters : ∀ s, D (swapAt s (0,3)) = D s ∧ D (swapAt s (1,4)) = D s ∧
    D (swapAt s (2,5)) = D s := by decide +kernel

noncomputable section
def hex (a b : ℝ) : Weight :=
  fun e => if e.2.val - e.1.val = 1 ∨ e = (0,5) then a else b

def augmented (J : Weight) (x y z : ℝ) (s : Config) :=
  exchange J D s + (x * (2 * (D (swapAt s (0,3)) : ℝ) - D s) +
    y * (2 * (D (swapAt s (1,4)) : ℝ) - D s) +
    z * (2 * (D (swapAt s (2,5)) : ℝ) - D s)) / 4

theorem scalar_shift (J : Weight) (x y z : ℝ) (s : Config) :
    augmented J x y z s = exchange J D s + (x+y+z)/4 * D s := by
  obtain ⟨u,v,w⟩ := diameters s
  rw [augmented,u,v,w]
  ring

theorem hex_eigen (a b : ℝ) : Eigen (hex a b) (-3*(a+b)/2) := by
  rw [eigen_iff]
  constructor
  · intro i
    fin_cases i
    · change a+a+a = a+a+a
      rfl
    · change a+b+b = b+b+a
      ring
    · change b+b+a = b+a+b
      ring
    · change b+b+a = a+b+b
      ring
  · simp [energy,model,strong,base,weak,hex]
    ring

theorem energy38 (a b c : ℝ) (s : Config) :
    augmented (hex a b) c c c s = (3/2 * (-a-b+c/2)) * psi38 s := by
  rw [prior,scalar_shift,hex_eigen a b s]
  ring

assert_kernel_only prior
assert_kernel_only diameters
assert_kernel_only scalar_shift
assert_kernel_only hex_eigen
assert_kernel_only energy38
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
