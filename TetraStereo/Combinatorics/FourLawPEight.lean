import TetraStereo.Combinatorics.FourLawPRows

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

namespace Select
variable {x y : ZMod n → Bool} {k l : ℕ}

/-- A certificate on the reference word alone. It is a linear system
on its ordinary two-point correlations across the unit steps. -/
def Selectable (x : ZMod n → Bool) : Prop :=
  ∃ (c : ℝ) (b : ZMod n → ℝ) (a d : (ZMod n)ˣ), Picks (selector c b) x a d

theorem conditional_eight (ht : TranslationBound n 3) (ub : wt x ≠ wt (flip x))
    (s : Selectable x) : parityCounts 8 x = parityCounts 8 y ↔ x ∈ views y := by
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun h => view_eq h 8⟩
  obtain ⟨c,b,a,d,sel⟩ := s
  rcases wt_layer (project_scans (by decide : 2 ≤ 8) eq.symm) with h|h
  · exact registered ht ⟨h,ub,eq⟩ (low_cost c b) sel
  have fy : flip y ∈ views y := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i;simp [flip,step]
  have e := registered ht (y := flip y) ⟨h,ub,eq.trans (view_eq fy 8).symm⟩ (low_cost c b) sel
  exact (cutoff (n := n) (k := orderAt n)).mp le_rfl x y
    ((view_eq e _).trans (view_eq fy _))

/-- In prime length the fourth-moment test costs eight sites even
when the independent composition would budget eighteen. -/
theorem prime_eight [Fact p.Prime] (hp : Odd p) (x y : ZMod p → Bool)
    (cert : Selectable x) : parityCounts 8 x = parityCounts 8 y ↔ x ∈ views y :=
  conditional_eight (prime_inner p) (no_tie hp x) cert

assert_kernel_only conditional_eight
assert_kernel_only prime_eight
#print axioms prime_eight

end Select

end Spectral

end Law

end
end TetraStereo.Four
