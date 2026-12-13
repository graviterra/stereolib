import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import TetraStereo.KernelOnly

/-! # Absolute linear measurements with unrestricted rivals

The source lies in a prescribed subspace P. A rival may lie anywhere.
Equality up to sign is tested after applying A, so adding a vector in
the common kernel always counts as trivial. The exact criterion needs
neither injectivity nor finite dimension. Only the final dimension
threshold uses the expected intersection dimensions.
-/

namespace TetraStereo.Combinatorics.ProjectedMeasurements

open Module

variable {V I D : Type*} [AddCommGroup V] [Module ℝ V]
  {A : V →ₗ[ℝ] (I → ℝ)} {x : V} {P U W : Submodule ℝ V}

/-- Kernel of the measurements indexed by S. -/
def vanish (A : V →ₗ[ℝ] (I → ℝ)) (S : Set I) : Submodule ℝ V where
  carrier := {u | ∀ i ∈ S, A u i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i hi
    simp [hu i hi, hv i hi]
  smul_mem' := by
    intro a u hu i hi
    simp [hu i hi]

def UniqueAt (A : V →ₗ[ℝ] (I → ℝ)) (x : V) : Prop :=
  ∀ y : V, (∀ i, |A y i| = |A x i|) → A y = A x ∨ A y = -A x

def UniqueOn (A : V →ₗ[ℝ] (I → ℝ)) (P : Submodule ℝ V) : Prop :=
  ∀ x ∈ P, UniqueAt A x

/-- For a decomposition x = u + w, the rival w − u agrees in magnitude.
Conversely, equal magnitudes split the indices according to sign. -/
theorem unique_at_iff :
    UniqueAt A x ↔ ∀ S : Set I, x ∈ vanish A S ⊔ vanish A Sᶜ →
      x ∈ vanish A S ∨ x ∈ vanish A Sᶜ := by
  constructor
  · intro unique S mem
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp mem
    have obs (i) : |A (w - u) i| = |A (u + w) i| := by
      by_cases hi : i ∈ S
      · simp [hu i hi]
      · simp [hw i hi]
    rcases unique (w - u) obs with eq | eq
    · right
      intro i hi
      have e := congrFun eq i
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply] at e ⊢
      linarith only [e, hw i hi]
    · left
      intro i hi
      have e := congrFun eq i
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at e ⊢
      linarith only [e, hu i hi]
  · intro split y obs
    let S := {i | A y i = A x i}
    have neg (i) (hi : i ∉ S) : A y i = -A x i :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_eq_sq_iff_abs_eq_abs _ _).mpr (obs i))).resolve_left hi
    have hu : x - y ∈ vanish A S := by
      intro i hi
      change A y i = A x i at hi
      simp [hi]
    have hw : x + y ∈ vanish A Sᶜ := by
      intro i hi
      simp [neg i hi]
    have mem : x ∈ vanish A S ⊔ vanish A Sᶜ := by
      apply ((vanish A S ⊔ vanish A Sᶜ).smul_mem_iff (two_ne_zero : (2 : ℝ) ≠ 0)).mp
      rw [two_smul, show x + x = (x - y) + (x + y) by abel]
      exact Submodule.add_mem_sup hu hw
    rcases split S mem with h | h
    · right
      funext i
      by_cases hi : i ∈ S
      · change A y i = A x i at hi
        simp [hi, h i hi]
      · exact neg i hi
    · left
      funext i
      by_cases hi : i ∈ S
      · exact hi
      · simp [neg i hi, h i hi]

/-- A subspace covered by two subspaces lies in one of them. -/
theorem two_cover (cover : ∀ x ∈ P, x ∈ U ∨ x ∈ W) : P ≤ U ∨ P ≤ W := by
  by_cases h : ∀ x ∈ P, x ∈ U
  · exact Or.inl (fun {_} hx => h _ hx)
  push Not at h
  obtain ⟨x, xp, xu⟩ := h
  have xw := (cover x xp).resolve_left xu
  right
  intro y yp
  rcases cover y yp with yu | yw
  · rcases cover (x + y) (P.add_mem xp yp) with su | sw
    · exact (xu (by simpa using U.sub_mem su yu)).elim
    · simpa using W.sub_mem sw xw
  · exact yw

theorem unique_on_iff :
    UniqueOn A P ↔ ∀ S : Set I,
      P ⊓ (vanish A S ⊔ vanish A Sᶜ) ≤ vanish A S ∨
      P ⊓ (vanish A S ⊔ vanish A Sᶜ) ≤ vanish A Sᶜ := by
  constructor
  · intro unique S
    exact two_cover (fun x h => unique_at_iff.mp (unique x h.1) S h.2)
  · intro split x hx
    apply unique_at_iff.mpr
    intro S mem
    exact (split S).imp (fun h => h ⟨hx, mem⟩) (fun h => h ⟨hx, mem⟩)

/-- The source map can itself have a kernel. Only its range matters. -/
theorem range_criterion [AddCommGroup D] [Module ℝ D] (X : D →ₗ[ℝ] V) :
    (∀ v y, (∀ i, |A y i| = |A (X v) i|) → A y = A (X v) ∨ A y = -A (X v)) ↔
      ∀ S : Set I,
        LinearMap.range X ⊓ (vanish A S ⊔ vanish A Sᶜ) ≤ vanish A S ∨
        LinearMap.range X ⊓ (vanish A S ⊔ vanish A Sᶜ) ≤ vanish A Sᶜ := by
  rw [← unique_on_iff]
  constructor
  · rintro h _ ⟨v, rfl⟩
    exact h v
  · exact fun h v => h _ ⟨v, rfl⟩

/-- The two partial kernels intersect in the common kernel. -/
theorem common_kernel (A : V →ₗ[ℝ] (I → ℝ)) (S : Set I) :
    vanish A S ⊓ vanish A Sᶜ = LinearMap.ker A := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    by_cases hi : i ∈ S
    · exact h.1 i hi
    · exact h.2 i hi
  · intro h
    exact ⟨fun i _ => congrFun h i, fun i _ => congrFun h i⟩

/-- The actual restriction of the output vector to the selected indices. -/
def rows (A : V →ₗ[ℝ] (I → ℝ)) (S : Set I) : V →ₗ[ℝ] (S → ℝ) where
  toFun x i := A x i
  map_add' x y := by ext; simp
  map_smul' t x := by ext; simp

section Dimension

variable [FiniteDimensional ℝ V]

/-- Minimal possible dimension of an intersection. Natural subtraction
takes the maximum with zero. -/
def Expected (P U : Submodule ℝ V) : Prop :=
  finrank ℝ (P ⊓ U : Submodule ℝ V) = finrank ℝ P + finrank ℝ U - finrank ℝ V

private theorem dim_strict (h : U ≤ W) (ne : ¬ W ≤ U) : finrank ℝ U < finrank ℝ W := by
  by_contra! bad
  exact ne (Submodule.eq_of_le_of_finrank_le h bad).ge

private theorem contained_bound {L : Submodule ℝ V} (sub : U ≤ L) (ne : ¬ L ≤ U)
    (small : Expected P U) (big : Expected P L) (inside : P ⊓ L ≤ U) :
    finrank ℝ P + finrank ℝ L ≤ finrank ℝ V := by
  have eq : P ⊓ L = P ⊓ U :=
    le_antisymm (le_inf inf_le_left inside) (inf_le_inf_left P sub)
  have lt := dim_strict sub ne
  unfold Expected at small big
  rw [eq] at big
  omega

theorem rank_nullity_rows (A : V →ₗ[ℝ] (I → ℝ)) (S : Set I) :
    finrank ℝ (LinearMap.range (rows A S)) + finrank ℝ (vanish A S) = finrank ℝ V := by
  have ker : LinearMap.ker (rows A S) = vanish A S := by
    ext x
    rw [LinearMap.mem_ker]
    exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩
  rw [← ker]
  exact (rows A S).finrank_range_add_finrank_ker

/-- When both parts lose rank, the source dimension cannot exceed the
sum of the two partial ranks minus the total rank. Conversely these
inequalities suffice under the stated intersection hypotheses. -/
theorem rank_threshold
    (general : ∀ S : Set I, Expected P (vanish A S) ∧
      Expected P (vanish A S ⊔ vanish A Sᶜ)) :
    UniqueOn A P ↔ ∀ S : Set I,
      finrank ℝ (LinearMap.range (rows A S)) < finrank ℝ (LinearMap.range A) →
      finrank ℝ (LinearMap.range (rows A Sᶜ)) < finrank ℝ (LinearMap.range A) →
      finrank ℝ P + finrank ℝ (LinearMap.range A) ≤
        finrank ℝ (LinearMap.range (rows A S)) + finrank ℝ (LinearMap.range (rows A Sᶜ)) := by
  rw [unique_on_iff]
  apply forall_congr'
  intro S
  let U := vanish A S
  let W := vanish A Sᶜ
  let L := U ⊔ W
  have whole := A.finrank_range_add_finrank_ker
  have first : finrank ℝ (LinearMap.range (rows A S)) + finrank ℝ U = finrank ℝ V :=
    rank_nullity_rows A S
  have second : finrank ℝ (LinearMap.range (rows A Sᶜ)) + finrank ℝ W = finrank ℝ V :=
    rank_nullity_rows A Sᶜ
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [common_kernel A S] at dim
  change finrank ℝ L + finrank ℝ (LinearMap.ker A) = finrank ℝ U + finrank ℝ W at dim
  have fit : Expected P L := (general S).2
  have ul : U ≤ L := le_sup_left
  have wl : W ≤ L := le_sup_right
  constructor
  · intro either lossU lossW
    have bound : finrank ℝ P + finrank ℝ L ≤ finrank ℝ V := by
      rcases either with u | w
      · apply contained_bound ul _ (general S).1 fit u
        intro incl
        have dimEq : finrank ℝ L ≤ finrank ℝ U := Submodule.finrank_mono incl
        omega
      · apply contained_bound wl _ (general Sᶜ).1 fit w
        intro incl
        have dimEq : finrank ℝ L ≤ finrank ℝ W := Submodule.finrank_mono incl
        omega
    omega
  · intro bound
    by_cases lu : L ≤ U
    · exact Or.inl (inf_le_right.trans lu)
    by_cases lw : L ≤ W
    · exact Or.inr (inf_le_right.trans lw)
    have ltU := dim_strict ul lu
    have ltW := dim_strict wl lw
    have enough := bound (by omega) (by omega)
    unfold Expected at fit
    have zero : finrank ℝ (P ⊓ L : Submodule ℝ V) = 0 := by omega
    have bot : P ⊓ L = ⊥ := Submodule.finrank_eq_zero.mp zero
    exact Or.inl (bot.le.trans bot_le)

end Dimension

assert_kernel_only TetraStereo.Combinatorics.ProjectedMeasurements.unique_at_iff
assert_kernel_only TetraStereo.Combinatorics.ProjectedMeasurements.two_cover
assert_kernel_only TetraStereo.Combinatorics.ProjectedMeasurements.unique_on_iff
assert_kernel_only TetraStereo.Combinatorics.ProjectedMeasurements.range_criterion
assert_kernel_only TetraStereo.Combinatorics.ProjectedMeasurements.common_kernel
assert_kernel_only TetraStereo.Combinatorics.ProjectedMeasurements.rank_nullity_rows
assert_kernel_only TetraStereo.Combinatorics.ProjectedMeasurements.rank_threshold

end TetraStereo.Combinatorics.ProjectedMeasurements
