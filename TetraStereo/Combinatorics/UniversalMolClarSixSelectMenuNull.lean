import TetraStereo.Combinatorics.UniversalMolClarSixSelectClassification

/-! # Normalized real amplitudes annihilating a short list of linear forms
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {J H T : Type*}

abbrev RVec (H : Type*) := H → ℝ
abbrev Reading (H : Type*) := Obs H →ₗ[ℝ] ℝ

variable [Fintype H]

def against (u : RVec H) : RVec H →ₗ[ℝ] ℝ where
  toFun v := ∑ s, u s * v s
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by simp [mul_sum,mul_left_comm]

theorem positive {u : RVec H} (n : u ≠ 0) : 0 < against u u := by
  obtain ⟨s,h⟩ := Function.ne_iff.mp n
  change u s ≠ 0 at h
  exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨s,mem_univ _,mul_self_pos.mpr h⟩

theorem normalize {u : RVec H} (n : u ≠ 0) :
    ∃ r : ℝ, against (r • u) (r • u) = 1/2 := by
  have t := positive n
  let r := Real.sqrt ((1/2)/against u u)
  refine ⟨r,?_⟩
  have e : against (r • u) (r • u) = (r*r) * against u u := by
    change (∑ i, r • u i * (r • u i)) = (r*r) * ∑ i, u i * u i
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [smul_eq_mul]; ring
  rw [e,show r*r = (1/2)/against u u from
    Real.mul_self_sqrt (div_pos (by norm_num) t).le,div_mul_cancel₀ _ t.ne']

variable [Fintype J] [Fintype T]

theorem null {V : RVec J →ₗ[ℝ] RVec H} (i : Function.Injective V)
    (L : T → RVec H →ₗ[ℝ] ℝ) (h : Fintype.card T < Fintype.card J) :
    ∃ x, against (V x) (V x) = 1/2 ∧ ∀ t, L t (V x) = 0 := by
  let F := (LinearMap.pi L).comp V
  have e : ¬ Function.Injective F := by
    intro m
    have g := LinearMap.finrank_le_finrank_of_injective (f := F) m
    rw [Module.finrank_pi,Module.finrank_pi] at g
    exact h.not_ge g
  rw [injective_iff_map_eq_zero] at e
  push Not at e
  obtain ⟨x,z,n⟩ := e
  obtain ⟨r,k⟩ := normalize (u := V x) (fun b => n (i (b.trans (map_zero V).symm)))
  refine ⟨r • x,by rw [map_smul,k],fun t => ?_⟩
  have g : L t (V x) = 0 := congrFun z t
  rw [map_smul,map_smul,g,smul_zero]

assert_kernel_only null
end
end TetraStereo.Clar.Six.Menu
