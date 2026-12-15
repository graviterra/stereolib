import TetraStereo.Combinatorics.UniversalOrbitTensorFinite
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# All infinite Boolean row counts are field-independent ranks

Any finite-dimensional piece contains only finitely many distinct
indicator functions. Even over much larger coefficient fields the
algebraic dimension of the span must therefore reach the infinite
cardinality of the row family. No restriction on overlap is needed.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open Set Submodule Cardinal
variable {X Y : Type} (R : X → Y → Prop) (K : Type) [Field K]

theorem row_card :
    #(range (incidence R K)) = #(range fun x => {y | R x y}) := by
  classical
  let code : Set Y → Y → K := fun s y => if y ∈ s then 1 else 0
  have inj : Function.Injective code := by
    intro a b h
    ext y
    have e := congrFun h y
    by_cases ha : y ∈ a <;> by_cases hb : y ∈ b <;> simp_all [code]
  have eq : incidence R K = code ∘ fun x => {y | R x y} := rfl
  rw [eq,range_comp]
  exact mk_image_eq inj

theorem subspace_finite (E : Submodule K (Y → K)) [FiniteDimensional K E] :
    (range (incidence R K) ∩ E : Set (Y → K)).Finite := by
  let S := {x : X // incidence R K x ∈ E}
  let T := fun x : S => R x.val
  have sub : span K (range (incidence T K)) ≤ E := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact i.property
  have d := FiniteDimensional.of_injective (Submodule.inclusion sub)
    (Submodule.inclusion_injective sub)
  apply ((finite_incidence_iff T K).mp d).subset
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem infinite_rank (h : ¬ (range fun x => {y | R x y}).Finite) :
    Module.rank K (span K (range (incidence R K))) = #(range fun x => {y | R x y}) := by
  classical
  let rows := range (incidence R K)
  rw [← row_card R K]
  refine le_antisymm (rank_span_le _) ?_
  obtain ⟨b,_,sp,ind⟩ := exists_linearIndependent K rows
  haveI : Infinite b := by
    refine ⟨fun fin => h ((finite_rows_iff R K).mp ?_)⟩
    change FiniteDimensional K (span K rows)
    rw [← sp]
    exact FiniteDimensional.span_of_finite K (finite_coe_iff.mp fin)
  let E := fun t : Finset b => span K (Subtype.val '' (t : Set b))
  let F := fun t : Finset b => (rows ∩ E t : Set (Y → K))
  have small (t : Finset b) : #(F t) ≤ #b := by
    haveI : FiniteDimensional K (E t) :=
      FiniteDimensional.span_of_finite K (t.finite_toSet.image _)
    exact (subspace_finite R K (E t)).lt_aleph0.le.trans (aleph0_le_mk _)
  have cover : rows ⊆ ⋃ t, F t := by
    intro v hv
    have m : v ∈ span K b := by rw [sp]; exact subset_span hv
    obtain ⟨t,sub,mem⟩ := mem_span_finite_of_mem_span m
    let u : Finset b := t.attach.image (fun i => ⟨i.val,sub i.property⟩)
    apply mem_iUnion.mpr
    refine ⟨u,hv,span_mono (s := (t : Set (Y → K))) ?_ mem⟩
    intro w hw
    exact ⟨⟨w,sub hw⟩,Finset.mem_image.mpr ⟨⟨w,hw⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩
  change #rows ≤ Module.rank K (span K rows)
  rw [← sp,rank_span_set ind]
  apply (mk_le_mk_of_subset cover).trans
  apply (mk_iUnion_le F).trans
  rw [mk_finset_of_infinite]
  exact (mul_le_mul_right (ciSup_le' small) _).trans_eq (mul_eq_self (aleph0_le_mk _))

assert_kernel_only row_card
assert_kernel_only subspace_finite
assert_kernel_only infinite_rank
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
