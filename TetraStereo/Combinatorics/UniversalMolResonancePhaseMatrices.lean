import TetraStereo.Combinatorics.UniversalMolResonancePhaseSelection

/-! # Exact exchange matrices and the four intercepts -/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
noncomputable section

/-- The matrices act on coefficient columns, without a Gram factor. -/
def matrices (x y z : ℝ) : BlockMatrices := fun b i j =>
  (x * cx b i j + y * cy b i j + z * cz b i j) / 36

def low (x y z : ℝ) := bottomEnergy (matrices x y z)

end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
