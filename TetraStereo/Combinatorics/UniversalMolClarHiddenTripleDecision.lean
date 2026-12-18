import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleVisibility

/-! # A deterministic decision and its one-copy success probability -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K]

def wordWinner (P Q : K → ℝ) (z : K) := decide (Q z ≤ P z)

/-- Equal-prior probability of correct discrimination. True denotes
acceptance of the first alternative. -/
def winChance (P Q : K → ℝ) (D : K → Bool) :=
  ∑ z, if D z then P z / 2 else Q z / 2

theorem wordWinner_chance {P Q : K → ℝ} (hp : Distribution P) (hq : Distribution Q) :
    winChance P Q (wordWinner P Q) = (1 + variation P Q) / 2 := by
  have e (z) : (if wordWinner P Q z then P z/2 else Q z/2) =
      (P z + Q z + |P z - Q z|)/4 := by
    by_cases t : Q z ≤ P z
    · rw [if_pos (show wordWinner P Q z = true from decide_eq_true t),abs_of_nonneg (sub_nonneg.mpr t)]
      ring
    rw [if_neg (show wordWinner P Q z ≠ true by simp [wordWinner,t]),abs_of_neg (sub_neg.mpr (not_le.mp t))]
    ring
  simp only [winChance,e,←sum_div,sum_add_distrib,hp.2,hq.2,variation]
  ring

theorem Layout.simultaneous_chance {I J : Type*} [Fintype I] [Fintype J]
    {m n : ℕ} {q : Scheme Site (m+1)} {c : ℝ}
    (l : Layout I J n) (pos : 0 < n) (h : PhaseData q c) :
    ∃ D, (3+c^n)/4 ≤ winChance (schemeTable (l.simultaneous q) (l.cat false))
      (schemeTable (l.simultaneous q) (l.cat true)) D := by
  refine ⟨wordWinner (schemeTable (l.simultaneous q) (l.cat false))
    (schemeTable (l.simultaneous q) (l.cat true)),?_⟩
  have p := l.simultaneous_valid h.valid
  rw [wordWinner_chance (scheme_dist p (l.energy pos false)) (scheme_dist p (l.energy pos true))]
  linarith only [l.simultaneous_visibility h]

assert_kernel_only wordWinner_chance
assert_kernel_only Layout.simultaneous_chance

end
end TetraStereo.Clar.Hidden
