import TetraStereo.Combinatorics.UniversalMolClarSixCurveNormalize

/-! # Phase retrieval on any finite-dimensional qubit space by a prescribed pair of product menus
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

variable {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {R : J → Dial} {F : V →ₗ[ℂ] Vector J} {n : ℕ}

def Recovers (R : J → Dial) (F : V →ₗ[ℂ] Vector J) (n : ℕ) : Prop :=
  ∀ x y,
    (∀ j : Fin (2*n-1), probability R (base j) (F x) = probability R (base j) (F y)) →
    (∀ j : Fin (2*n-3), probability R (extra j) (F x) = probability R (extra j) (F y)) →
      ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y

omit [FiniteDimensional ℂ V] in
theorem from_curve (d : 2 ≤ n)
    (h : Reads R ((response J).comp F))
    (w : ∀ x, Low (restrict R (response J (F x))) n) :
    Recovers R F n := by
  intro x y a b
  obtain ⟨c,e,k⟩ := parallel (w x) (w y) d
    (fun j => probability_eq R (base_neg _) (a j))
    (fun j => probability_eq R (extra_neg _) (b j))
  refine ⟨c,e,h.detect ?_⟩
  intro z
  rw [map_smul,Pi.smul_apply]
  exact k z

/-- The 2n−1 real probabilities and 2n−3 complex probabilities are
single outcomes in normalized product bases, fixed independently of
the unknown vector. There is no nonvanishing-coefficient hypothesis. -/
theorem phase_retrieval (i : Function.Injective F) (q : Module.finrank ℂ V = n)
    (d : 2 ≤ n) :
    ∃ R : J → Dial, cost (univ : Finset J).toList R < n ∧ Recovers R F n := by
  obtain ⟨R,w,h,b⟩ := segre (F := (response J).comp F) univ.nodup_toList
    (by omega) (fun x => response_multi (F x)) ((response_inj J).comp i)
  rw [q] at w b
  exact ⟨R,w,from_curve d h b⟩

theorem subspace_retrieval (U : Submodule ℂ (Vector J)) (q : Module.finrank ℂ U = n)
    (d : 2 ≤ n) : ∃ R : J → Dial, cost (univ : Finset J).toList R < n ∧
    Recovers R U.subtype n :=
  phase_retrieval U.subtype_injective q d

theorem scalar_count (d : 2 ≤ n) : (2*n-1) + (2*n-3) = 4*n-4 := by omega

assert_kernel_only phase_retrieval
assert_kernel_only subspace_retrieval
assert_kernel_only scalar_count
end
end TetraStereo.Clar.Six.Curve
