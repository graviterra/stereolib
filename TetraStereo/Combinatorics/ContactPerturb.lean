import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TetraStereo.KernelOnly

/-! # Preserving independence with one spare perturbation

Permute all m+1 labelled perturbations, including the spare. At any
permutation admitting no rank-increasing swap, a nonzero dependence
forces every perturbation to agree with the spare modulo the row span.
Appending the spare to one active row then recovers the original
independent family in the new span. This works over any field.
-/

namespace TetraStereo.Combinatorics.ContactPerturb

open Finset Module

variable {I K V : Type*} [Fintype I] [Field K] [AddCommGroup V] [Module K V]

abbrev space (K : Type*) [Field K] [Module K V] (D : I → V) :=
  Submodule.span K (Set.range D)

def shifted (L : I → V) (b : Option I → V) (i : I) := L i + b (some i)

omit [Fintype I] in
private theorem contains (K : Type*) [Field K] [Module K V] (D : I → V) (i : I) :
    D i ∈ space K D := Submodule.subset_span ⟨i,rfl⟩

/-- A dependence detecting a rank-one change places its direction and
all original rows in the new span. -/
theorem gain {D E : I → V} {c : I → K} (rel : ∑ i, c i • D i = 0)
    (q : V) (δ : I → K) (change : ∀ i, E i = D i + δ i • q)
    (nz : ∑ i, c i * δ i ≠ 0) :
    q ∈ space K E ∧ space K D ≤ space K E := by
  have comb : (∑ i, c i • E i) = (∑ i, c i * δ i) • q := by
    simp_rw [change,smul_add,smul_smul]
    rw [sum_add_distrib,rel,zero_add,sum_smul]
  have seen : q ∈ space K E := by
    apply ((space K E).smul_mem_iff nz).mp
    rw [← comb]
    exact (space K E).sum_mem (fun i _ => (space K E).smul_mem _ (contains K E i))
  refine ⟨seen,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  have h := (space K E).sub_mem (contains K E i) ((space K E).smul_mem (δ i) seen)
  rwa [change,add_sub_cancel_right] at h

variable [DecidableEq I]

/-- Extend a dependence to the spare position with coefficient zero. -/
def coeff (c : I → K) : Option I → K
  | none => 0
  | some i => c i

private theorem single_sum (c : I → K) (u : Option I) :
    (∑ i, c i * (if some i = u then 1 else 0)) = coeff c u := by
  cases u <;> simp [coeff,mul_ite]

/-- A local optimum tests exchanges with every position, including
the spare. -/
def Stable (K : Type*) [Field K] [Module K V] (L : I → V) (b : Option I → V) : Prop :=
  ∀ u v, finrank K (space K (shifted L (b ∘ Equiv.swap u v))) ≤
    finrank K (space K (shifted L b))

theorem swap_relation {L : I → V} {b : Option I → V} (best : Stable K L b)
    {c : I → K} (rel : ∑ i, c i • shifted L b i = 0)
    {u v : Option I} (ne : coeff c u ≠ coeff c v) :
    b v - b u ∈ space K (shifted L b) := by
  have uv : u ≠ v := fun eq => ne (congrArg _ eq)
  let δ := fun i => (if some i = u then (1 : K) else 0) - (if some i = v then 1 else 0)
  have nz : ∑ i, c i * δ i ≠ 0 := by
    simp only [δ,mul_sub,sum_sub_distrib,single_sum]
    exact sub_ne_zero.mpr ne
  have change (i) : shifted L (b ∘ Equiv.swap u v) i =
      shifted L b i + δ i • (b v - b u) := by
    by_cases hu : some i = u
    · simp [δ,shifted,hu,uv,add_assoc]
    by_cases hv : some i = v
    · simp [δ,shifted,hv,uv.symm,add_assoc]
    simp [δ,shifted,hu,hv,Equiv.swap_apply_of_ne_of_ne hu hv]
  obtain ⟨seen,le⟩ := gain rel _ _ change nz
  haveI : FiniteDimensional K (space K (shifted L (b ∘ Equiv.swap u v))) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  rw [Submodule.eq_of_le_of_finrank_le le (best u v)]
  exact seen

/-- In a deficient local optimum every perturbation has the same
residue as the spare. -/
theorem congruent {L : I → V} {b : Option I → V} (best : Stable K L b)
    {c : I → K} (rel : ∑ i, c i • shifted L b i = 0) {i : I} (active : c i ≠ 0)
    (j : I) : b (some j) - b none ∈ space K (shifted L b) := by
  by_cases z : c j = 0
  · have a := swap_relation best rel (u := none) (v := some i) (Ne.symm active)
    have b' := swap_relation best rel (u := some i) (v := some j) (by
      change c i ≠ c j
      rwa [z])
    have h := (space K (shifted L b)).add_mem b' a
    rwa [sub_add_sub_cancel] at h
  · exact swap_relation best rel (u := none) (v := some j) (Ne.symm z)

/-- Append the spare to the specified row, leaving it unused for `none`. -/
def repaired (L : I → V) (b : Option I → V) (u : Option I) (j : I) :=
  shifted L b j + if some j = u then b none else 0

/-- At any local optimum one append suffices, with no further swaps. -/
theorem repair {L : I → V} {b : Option I → V} (ind : LinearIndependent K L)
    (best : Stable K L b) : ∃ u, LinearIndependent K (repaired L b u) := by
  by_cases good : LinearIndependent K (shifted L b)
  · refine ⟨none, ?_⟩
    have eq : repaired L b none = shifted L b := by funext j; simp [repaired]
    rwa [eq]
  obtain ⟨c,rel,i,active⟩ := Fintype.not_linearIndependent_iff.mp good
  let E := repaired L b (some i)
  let δ := fun j => if some j = some i then (1 : K) else 0
  have change (j) : E j = shifted L b j + δ j • b none := by
    by_cases eq : j = i <;> simp [E,repaired,δ,eq]
  have nz : ∑ j, c j * δ j ≠ 0 := by simpa [δ,mul_ite] using active
  obtain ⟨seen,le⟩ := gain rel _ _ change nz
  have cover : space K L ≤ space K E := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    have q := (space K E).add_mem (le (congruent best rel active j)) seen
    rw [sub_add_cancel] at q
    have h := (space K E).sub_mem (le (contains K (shifted L b) j)) q
    rwa [shifted,add_sub_cancel_right] at h
  haveI : FiniteDimensional K (space K E) := Module.Finite.span_of_finite K (Set.finite_range _)
  exact ⟨some i, linearIndependent_iff_card_le_finrank_span.mpr
    ((linearIndependent_iff_card_le_finrank_span.mp ind).trans (Submodule.finrank_mono cover))⟩

def group (π : Equiv.Perm (Option I)) (u : Option I) (i : I) : Finset (Option I) :=
  if some i = u then {π (some i), π none} else {π (some i)}

/-- Every finite independent family can absorb one labelled perturbation
per row, with at most one row taking a second perturbation. Equal vectors
at different positions are allowed. -/
theorem groups {L : I → V} (ind : LinearIndependent K L) (B : Option I → V) :
    ∃ A : I → Finset (Option I), (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 2) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, (A i).card = 2 → (A j).card = 2 → i = j) ∧
      LinearIndependent K (fun i => L i + ∑ j ∈ A i, B j) := by
  let rank := fun π : Equiv.Perm (Option I) => finrank K (space K (shifted L (B ∘ π)))
  obtain ⟨π,_,maximal⟩ := exists_max_image univ rank univ_nonempty
  have best : Stable K L (B ∘ π) := by
    intro u v
    exact maximal ((Equiv.swap u v).trans π) (mem_univ _)
  obtain ⟨u,hu⟩ := repair ind best
  let A := group π u
  have size (i) : (A i).card = if some i = u then 2 else 1 := by
    by_cases eq : some i = u
    · subst u
      simp [A,group]
    · simp [A,group,eq]
  refine ⟨A,fun i => ?_,fun i j ne => ?_,fun i j hi hj => ?_,?_⟩
  · rw [size]
    split <;> decide
  · by_cases hi : some i = u <;> by_cases hj : some j = u
    · exact (ne (Option.some.inj (hi.trans hj.symm))).elim
    all_goals simp [A,group,hi,hj,ne]
  · have ei : some i = u := by
      by_contra h
      simp [size,h] at hi
    have ej : some j = u := by
      by_contra h
      simp [size,h] at hj
    exact Option.some.inj (ei.trans ej.symm)
  · have eq : (fun i => L i + ∑ j ∈ A i, B j) = repaired L (B ∘ π) u := by
      funext i
      by_cases h : some i = u
      · subst u
        simp [A,group,repaired,shifted,add_assoc]
      · simp [A,group,h,repaired,shifted]
    rwa [eq]

assert_kernel_only TetraStereo.Combinatorics.ContactPerturb.gain
assert_kernel_only TetraStereo.Combinatorics.ContactPerturb.swap_relation
assert_kernel_only TetraStereo.Combinatorics.ContactPerturb.congruent
assert_kernel_only TetraStereo.Combinatorics.ContactPerturb.repair
assert_kernel_only TetraStereo.Combinatorics.ContactPerturb.groups

end TetraStereo.Combinatorics.ContactPerturb
