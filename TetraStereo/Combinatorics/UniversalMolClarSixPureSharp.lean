import TetraStereo.Combinatorics.UniversalMolClarSixPureCriterion

/-! # The supplementary order drops to four for pure real targets

The lower pair already consists of normalized real matching
vectors. Every reduction through three sites agrees, including
the imaginary Pauli entries.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Quantum Inertia Support
open scoped Classical ComplexConjugate
noncomputable section

theorem circle_drawn (u : ℂ) : Drawn G.edge (Circle.ensemble u) := by
  rw [Circle.ensemble,circle]
  exact state_drawn _ _

theorem circle_distinct : gram (Circle.ensemble 1) ≠ gram (Circle.ensemble (-1)) := by
  have n : Circle.normalize ≠ 0 := by
    intro z
    have t := Circle.normalize_norm
    rw [z,map_zero] at t
    norm_num at t
  rw [Circle.ensemble,Circle.ensemble,circle,circle,mul_one,mul_neg,mul_one]
  exact (antipodes n n).2

theorem circle_low : UpTo 3 (Circle.ensemble 1) (Circle.ensemble (-1)) := by
  apply up_to_iff.mpr
  exact fun _ h => Circle.all_three (by simp) (by simp) (by simp) h

theorem lower :
    ∃ f g : State → ℂ, RealVec f ∧ RealVec g ∧
      Drawn G.edge (vector f) ∧ Drawn G.edge (vector g) ∧
      energy (vector f) = 1 ∧ energy (vector g) = 1 ∧
      SameZ (vector f) (vector g) ∧ UpTo 3 (vector f) (vector g) ∧
      gram (vector f) ≠ gram (vector g) :=
  ⟨Circle.psi 1,Circle.psi (-1),Circle.real_rays.1,Circle.real_rays.2.1,
    circle_drawn _,circle_drawn _,(Circle.normalization _ (by simp)).2,
    (Circle.normalization _ (by simp)).2,
    Circle.same_coordinates (by simp) (by simp),circle_low,circle_distinct⟩

def Enough (t : ℕ) :=
  ∀ {r : ℕ} (f : State → ℂ) (A : Ens State r),
    RealRay f → Drawn G.edge (vector f) → TotalSinglet A →
    energy (vector f) = 1 → energy A = 1 → SameZ (vector f) A →
    UpTo t (vector f) A → gram (vector f) = gram A

theorem four_sharp (t : ℕ) : Enough t ↔ 4 ≤ t := by
  constructor
  · intro h
    by_contra n
    obtain ⟨f,g,a,_,u,v,c,d,z,k,l⟩ := lower
    have w : RealRay f := ⟨1,by simp,fun i => by simp only [one_mul];exact a i⟩
    exact l (h f (vector g) w u v.singlet c d z fun S m => k S (by omega))
  intro n _ f A h u v _ _ z o
  exact ray_singlet h u v z (up_to_iff.mp o _ (by rw [weight_four];exact n))

assert_kernel_only lower
assert_kernel_only four_sharp
end
end TetraStereo.Clar.Patch50.Rigidity
