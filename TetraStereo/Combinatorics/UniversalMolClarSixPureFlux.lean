import TetraStereo.Combinatorics.UniversalMolClarSixPureExpansion

/-! # Signed columns are conservative on every cluster

A coordinate cannot carry nonzero discrepancy by itself in a
cluster of signed contrasts. No independence of the contrasts
is required here.
-/
namespace TetraStereo.Clar.Six.Pure
open Finset Matching MvPolynomial Columns
open scoped Classical
noncomputable section

variable {J D K : Type*} [Fintype J] [DecidableEq D] {s : J → Bool → D} {a : J → ℂ} {d : D}

def flux (s : J → Bool → D) (a : J → ℂ) (d : D) :=
  ∑ j, ((if s j false = d then a j else 0) - (if s j true = d then a j else 0))

theorem incident (h : flux s a d ≠ 0) : ∃ j u, s j u = d := by
  by_contra! n
  apply h
  simp [flux,n]

variable [Fintype D] {k : J → K}

theorem cluster (h : ∀ j u i v, s j u = s i v → k j = k i)
    (z : flux s a d ≠ 0) :
    ∃ j u i v, s j u = d ∧ k j = k i ∧ s i v ≠ d ∧ flux s a (s i v) ≠ 0 := by
  obtain ⟨j,u,rfl⟩ := incident z
  let W := univ.filter fun x => ∃ i v, k j = k i ∧ s i v = x
  have step (i : J) (v : Bool) : s i v ∈ W ↔ k j = k i := by
    simp only [W,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨t,w,e,f⟩
      exact e.trans (h t w i v f)
    exact fun e => ⟨i,v,e,rfl⟩
  have van : ∑ x ∈ W, flux s a x = 0 := by
    rw [flux_sum]
    apply sum_eq_zero
    intro i _
    simp only [sum_sub_distrib,sum_ite_eq,step,sub_self]
  refine ⟨j,u,?_⟩
  by_contra! n
  rw [sum_eq_single_of_mem (s j u) ((step j u).mpr rfl)] at van
  · exact z van
  intro t mem ne
  obtain ⟨i,v,e,rfl⟩ := (mem_filter.mp mem).2
  exact n i v rfl e ne
where
  flux_sum (W : Finset D) : ∑ x ∈ W, flux s a x =
      ∑ i, ∑ x ∈ W, ((if s i false = x then a i else 0) -
        (if s i true = x then a i else 0)) :=
    sum_comm

variable {I : Type*} [Fintype I] {E : I → I → Prop}

theorem combination_flux [DecidableEq (Double E)] (g : J → Bool → Double E) (a : J → ℂ) :
    Stripe.combination (flux g a) =
      ∑ j, C (a j) * (column (g j false) - column (g j true)) := by
  simp only [Stripe.combination,flux,map_sum,map_sub,sum_mul,sub_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have q (b : Bool) : ∑ d, C (if g j b = d then a j else 0) * column d =
      C (a j) * column (g j b) := by
    rw [sum_eq_single_of_mem (g j b) (mem_univ _),if_pos rfl]
    intro d _ n
    simp [n.symm]
  rw [sum_sub_distrib,mul_sub]
  exact congrArg₂ (· - ·) (q false) (q true)

assert_kernel_only cluster
assert_kernel_only combination_flux
end
end TetraStereo.Clar.Six.Pure
