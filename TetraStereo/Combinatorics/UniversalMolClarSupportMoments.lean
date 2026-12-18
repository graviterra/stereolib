import TetraStereo.Combinatorics.UniversalMolClarSupportQuarter
import TetraStereo.Combinatorics.UniversalMolClarSupportEnsembles

/-! # Spin projection from two measured second moments

For an even number of spin halves the total-spin leakage is at most
the sum of the common-X and common-Z second moments, in units where
the two single-spin outcomes are plus and minus one half.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ}

def moment (A : Ens (Spin V) r) :=
  ∑ x, Complex.normSq (magnet x) * ∑ j, Complex.normSq (A x j)

def spinCost (A : Ens (Spin V) r) := (moment A + moment (xSetting A)) / 4

theorem moment_nonneg (A : Ens (Spin V) r) : 0 ≤ moment A :=
  sum_nonneg fun _ _ => mul_nonneg (Complex.normSq_nonneg _)
    (sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem spinCost_nonneg (A : Ens (Spin V) r) : 0 ≤ spinCost A :=
  div_nonneg (add_nonneg (moment_nonneg _) (moment_nonneg _)) (by norm_num)

theorem moment_columns (A : Ens (Spin V) r) :
    moment A = ∑ j, mass (diagonalZ (ket A j)) := by
  simp only [moment,mass,diagonalZ,ket,map_mul,mul_sum]
  rw [sum_comm]

theorem second_x (f : Spin V → ℂ) :
    mass (diagonalZ (inX f)) = mass (collective univ f) := by
  have t : diagonalZ (inX f) = turn xGate (collective univ f) :=
    funext fun x => (inX_collective f x).symm
  rw [t,turn_mass gate_ortho]

theorem cost_columns (A : Ens (Spin V) r) :
    spinCost A = ∑ j, (mass (diagonalZ (ket A j)) + mass (collective univ (ket A j))) / 4 := by
  have p (j : Fin r) : ket (xSetting A) j = inX (ket A j) := rfl
  simp only [spinCost,moment_columns,p,second_x,← sum_add_distrib,div_eq_mul_inv,sum_mul]

theorem parallelogram (f g : Spin V → ℂ) :
    mass (f+g) + mass (f-g) = 2 * (mass f + mass g) := by
  simp only [mass,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [Pi.add_apply,Pi.sub_apply,Complex.normSq_add,Complex.normSq_sub]
  ring

theorem two_moments (f : Spin V → ℂ) :
    mass (diagonalZ f) + mass (collective univ f) =
      2 * (mass (ladder false (turn quarter f)) + mass (ladder true (turn quarter f))) := by
  rw [← turn_mass quarter_orthogonal (diagonalZ f),
    ← turn_mass quarter_orthogonal (collective univ f),turn_x,← parallelogram,add_comm]
  congr 1
  exact sum_congr rfl fun x _ => by
    rw [turn_z,map_mul,Complex.normSq_neg,Complex.normSq_I,one_mul,Pi.sub_apply]

theorem spin_gap (card : Fintype.card V = 2*m) (f : Spin V → ℂ) :
    ∃ g, Regular univ g ∧
      mass (f-g) ≤ (mass (diagonalZ f) + mass (collective univ f)) / 4 ∧
      ∀ z, Regular univ z → pairing (f-g) z = 0 := by
  obtain ⟨y,h,u,o⟩ := ladder_gap card (turn quarter f)
  obtain ⟨g,rfl⟩ := turn_surjective quarter_orthogonal y
  refine ⟨g,ground_iff.mp h,?_,?_⟩
  · rw [← map_sub,turn_mass quarter_orthogonal] at u
    rw [two_moments]
    linarith
  intro z p
  rw [← turn_pair quarter_orthogonal,map_sub]
  exact o _ (ground_iff.mpr p)

assert_kernel_only cost_columns
assert_kernel_only two_moments
assert_kernel_only spin_gap
end
end TetraStereo.Clar.Support
