import TetraStereo.Combinatorics.UniversalMolClarSpectralMarginals

/-! # Real pure targets

A positive real matrix of rank at most one admits a real vector
representative. This identifies the earlier real-vector predicate
with the ordinary physical matrix condition, including the zero
matrix prior to normalization.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {H D : Type*} {k i : ℕ}

theorem real_vector {A : Ens H 1} (h : Ranks.RealDensity A) :
    ∃ v : H → ℂ, RealVec v ∧ gram A = gram (vector v) := by
  by_cases u : ∀ x, A x 0 = 0
  · exact ⟨0,fun x => by simp,by funext x y;simp [gram,vector,u]⟩
  obtain ⟨x,n⟩ := not_forall.mp u
  let c := Real.sqrt (Complex.normSq (A x 0))
  have pos : 0 < c := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr n)
  have nc := Complex.ofReal_ne_zero.mpr pos.ne'
  have sq : (c:ℂ) * c = conj (A x 0) * A x 0 := by
    rw [← Complex.ofReal_mul]
    unfold c
    rw [Real.mul_self_sqrt (Complex.normSq_nonneg _),Complex.normSq_eq_conj_mul_self]
  refine ⟨fun y => gram A x y / c,fun y => ?_,?_⟩
  · rw [map_div₀,h x y,Complex.conj_ofReal]
  funext y z
  simp only [gram,vector,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton,
    map_div₀,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero nc nc),sq]
  ring

theorem real_pure_iff [Fintype H] (A : Ens H i) :
    Ranks.RealBudget A 1 ↔ ∃ v : H → ℂ, RealVec v ∧ gram A = gram (vector v) := by
  constructor
  · intro h
    obtain ⟨B,b⟩ := positive_factor_iff.mp ⟨density_pos A,(rank_iff A 1).mp h.1⟩
    have e := density_eq_iff.mp b
    obtain ⟨v,a,g⟩ := real_vector (((Ranks.real_budget_eq e _).mp h).2)
    exact ⟨v,a,e.trans g⟩
  rintro ⟨v,a,g⟩
  refine (Ranks.real_budget_eq g _).mpr ⟨Ranks.rank_self _,?_⟩
  intro x y
  simp [gram,vector,a x,a y]

variable [Fintype D] [DecidableEq D]

theorem real_pure_physical (A : Ens (Lab (Fin k) D) i) :
    RealPure A ↔ Supported (density A) ∧ (density A).rank ≤ 1 ∧ IsReal (density A) := by
  rw [supported_iff,← real_budget_iff]
  constructor
  · rintro ⟨v,a,g⟩
    exact ⟨⟨_,_,g⟩,(Ranks.real_budget_eq g _).mpr
      ((Ranks.real_budget_prepare _ _).mpr ((real_pure_iff _).mpr ⟨v,a,rfl⟩))⟩
  rintro ⟨⟨j,B,b⟩,h⟩
  have lim := (Ranks.real_budget_prepare B 1).mp ((Ranks.real_budget_eq b _).mp h)
  obtain ⟨v,a,g⟩ := (real_pure_iff _).mp lim
  exact ⟨v,a,b.trans ((prepare_inj ..).mpr g)⟩

assert_kernel_only real_vector
assert_kernel_only real_pure_iff
assert_kernel_only real_pure_physical
end
end TetraStereo.Clar.Quantum.Spectral
