import TetraStereo.Combinatorics.UniversalHingeNet

/-! # Common span with freedom on one side

A network admits the common separation t and all separations in one
of two specified ranges around it. No direct bond joins its endpoints. -/

namespace TetraStereo.Combinatorics.Universal.Hinge

def Room (t : ℝ) (N : Net) :=
  N.direct = false ∧ N.Fits t ∧
    ((∀ d : ℝ, 2*t/3 < d → d ≤ t → N.Fits d) ∨
      (∀ d : ℝ, t ≤ d → d ≤ 5*t/3 → N.Fits d))

end TetraStereo.Combinatorics.Universal.Hinge
