import TetraStereo.Combinatorics.UniversalMolResonancePhaseDiagram
import TetraStereo.Combinatorics.UniversalMolResonancePhaseDecoupled
import TetraStereo.Combinatorics.UniversalMolResonancePhaseWidths

/-!
# No intermediate spin can be skipped when the triangles interact

B is in energy units. A negative first crossing removes the singlet
from the physical phase diagram. At zero intertriangle coupling the
spin-two interval collapses exactly. All boundary inequalities are closed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
noncomputable section

def firstField (x y z : ℝ) := low x y z 1 - low x y z 0
def middleField (x y z : ℝ) := low x y z 2 - low x y z 1
def saturation (x y z : ℝ) := max (x/2+y+3*z/2) (max (3*x/2+3*z/2) (2*z))

/-- The first interval is clipped at field magnitude zero. -/
theorem separation (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x+y+z)/16 ≤ middleField x y z - max 0 (firstField x y z) ∧
    z/6 ≤ saturation x y z - middleField x y z := by
  obtain ⟨p,q,r⟩ := widths x y z hx hy hz
  unfold middleField firstField saturation
  rw [← high_gap x y z hz]
  refine ⟨?_,r⟩
  rw [le_sub_comm]
  exact max_le (by linarith only [p,hx,hy,hz]) (by linarith only [q])

/-- The four spin sectors of the original 64-dimensional Hamiltonian,
including coincidences between adjacent crossing fields. -/
theorem nonnegative_diagram (x y z B : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (GroundSpin x y z B 0 ↔ |B| ≤ firstField x y z) ∧
    (GroundSpin x y z B 1 ↔ firstField x y z ≤ |B| ∧ |B| ≤ middleField x y z) ∧
    (GroundSpin x y z B 2 ↔ middleField x y z ≤ |B| ∧ |B| ≤ saturation x y z) ∧
    (GroundSpin x y z B 3 ↔ saturation x y z ≤ |B|) := by
  obtain ⟨_,u,v⟩ := widths x y z hx hy hz
  have a : firstField x y z ≤ middleField x y z := by
    unfold firstField middleField
    linarith only [hx,hy,hz,u]
  have b : middleField x y z ≤ low x y z 3 - low x y z 2 := by
    unfold middleField
    linarith only [hz,v]
  simp only [diagram]
  unfold saturation
  rw [← high_gap x y z hz]
  exact ⟨plateau_zero _ B a b, plateau_one _ B a b, plateau_two _ B a b,
    plateau_three _ B a b⟩

/-- Strictly positive intertriangle exchange is necessary and sufficient
for a positive-width spin-two plateau in the nonnegative cone. -/
theorem opens_iff (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    middleField x y z < saturation x y z ↔ 0 < z := by
  constructor
  · intro h
    rcases hz.eq_or_lt with a|b
    · subst z
      unfold middleField saturation at h
      rw [← high_gap x y 0 le_rfl] at h
      linarith only [h,(decoupled x y).2]
    exact b
  · intro h
    linarith only [h,(separation x y z hx hy hz).2]

/-- On each open interval its indicated total spin is the only winning spin. -/
theorem no_skip (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) :
    (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ (x+y+z)/16 ≤ b-a ∧
      ∀ B : ℝ, a < |B| → |B| < b → ∀ t, GroundSpin x y z B t ↔ t = 1) ∧
    (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ z/6 ≤ b-a ∧
      ∀ B : ℝ, a < |B| → |B| < b → ∀ t, GroundSpin x y z B t ↔ t = 2) := by
  have p := separation x y z hx hy hz.le
  have h₀ := le_max_left (0 : ℝ) (firstField x y z)
  have h₁ := le_max_right (0 : ℝ) (firstField x y z)
  have h₂ : max 0 (firstField x y z) < middleField x y z := by
    linarith only [p.1,hx,hy,hz]
  have h₃ := (opens_iff x y z hx hy hz.le).mpr hz
  constructor
  · refine ⟨_,_,h₀,h₂,p.1,?_⟩
    intro B u v t
    obtain ⟨a,b,c,d⟩ := nonnegative_diagram x y z B hx hy hz.le
    have g := lt_of_le_of_lt h₁ u
    have k := lt_trans v h₃
    have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;>
      simp only [a,b,c,d,false_and,g.le,v.le,not_le.mpr g,not_le.mpr v,not_le.mpr k] <;> decide
  · refine ⟨_,_,le_trans h₀ h₂.le,h₃,p.2,?_⟩
    intro B u v t
    obtain ⟨a,b,c,d⟩ := nonnegative_diagram x y z B hx hy hz.le
    have g := lt_of_le_of_lt h₁ (lt_trans h₂ u)
    have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;>
      simp only [a,b,c,d,and_false,u.le,v.le,not_le.mpr g,not_le.mpr u,not_le.mpr v] <;> decide

assert_kernel_only separation
assert_kernel_only nonnegative_diagram
assert_kernel_only opens_iff
assert_kernel_only no_skip
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
