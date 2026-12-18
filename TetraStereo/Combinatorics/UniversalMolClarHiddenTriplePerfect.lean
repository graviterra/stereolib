import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleParity
import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleDecision

/-! # One-copy error zero under both alternatives in four real rounds -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Fintype K]

def Perfect (P Q : K → ℝ) (D : K → Bool) :=
  ∀ z, (P z ≠ 0 → D z = true) ∧ (Q z ≠ 0 → D z = false)

theorem perfect_of_win {P Q : K → ℝ} {D : K → Bool}
    (hp : Distribution P) (hq : Distribution Q) (s : 1 ≤ winChance P Q D) :
    winChance P Q D = 1 ∧ Perfect P Q D := by
  let loss (z) := if D z then Q z / 2 else P z / 2
  have e : winChance P Q D + ∑ z, loss z = 1 := by
    rw [winChance,←sum_add_distrib]
    have t (z) : (if D z then P z/2 else Q z/2) + loss z = P z/2 + Q z/2 := by
      unfold loss
      cases D z <;> simp [add_comm]
    simp only [t,sum_add_distrib,←sum_div,hp.2,hq.2]
    norm_num
  have n (z) : 0 ≤ loss z := by
    unfold loss
    split
    · exact div_nonneg (hq.1 z) (by norm_num)
    exact div_nonneg (hp.1 z) (by norm_num)
  refine ⟨le_antisymm ((le_add_of_nonneg_right (sum_nonneg fun z _ => n z)).trans_eq e) s,?_⟩
  intro z
  have t : loss z = 0 := by
    have b : loss z ≤ ∑ y, loss y := single_le_sum (fun y _ => n y) (mem_univ z)
    linarith only [b,e,s,n z]
  cases a : D z <;> simp [loss,a] at t ⊢ <;> simp [t]

theorem Layout.perfect_four {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (l : Layout I J n) (pos : 0 < n) :
    ∃ D, winChance (schemeTable (l.simultaneous realCircuit) (l.cat false))
      (schemeTable (l.simultaneous realCircuit) (l.cat true)) D = 1 ∧
      Perfect (schemeTable (l.simultaneous realCircuit) (l.cat false))
        (schemeTable (l.simultaneous realCircuit) (l.cat true)) D := by
  obtain ⟨D,e⟩ := l.simultaneous_chance pos fourth_data
  have h := l.simultaneous_valid realCircuit_valid
  exact ⟨D,perfect_of_win (scheme_dist h (l.energy pos false))
    (scheme_dist h (l.energy pos true)) (by norm_num at e; exact e)⟩

assert_kernel_only perfect_of_win
assert_kernel_only Layout.perfect_four

end
end TetraStereo.Clar.Hidden
