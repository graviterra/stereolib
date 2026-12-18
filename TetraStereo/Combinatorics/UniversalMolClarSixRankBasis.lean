import TetraStereo.Combinatorics.UniversalMolClarSixRankTranscend

/-! # Algebraic control sets and their augmentation
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame

def Covers (T S : Finset ℂ) : Prop := ∀ z ∈ S, Over T z

variable {S B T U : Finset ℂ} {x : ℂ}

theorem Covers.mono (h : Covers T S) (t : T ⊆ U) : Covers U S :=
  fun z m => over_iff.mpr (M.closure_mono (coe_subset.mpr t) (over_iff.mp (h z m)))

theorem Covers.trans (h : Covers T S) (g : Covers U T) : Covers U S := by
  intro z m
  have p : (T : Set ℂ) ⊆ M.closure (U : Set ℂ) := fun _ e => over_iff.mp (g _ e)
  apply over_iff.mpr
  rw [← M.closure_closure]
  exact M.closure_mono p (over_iff.mp (h _ m))

theorem Covers.union (a : Covers T S) (b : Covers T U) : Covers T (S ∪ U) :=
  fun z m => (mem_union.mp m).elim (a z) (b z)

theorem covers_of_subset (a : S ⊆ T) : Covers T S :=
  fun _ m => over_mem (a m)

theorem extend_set (h : Indep B) (s : B ⊆ S) :
    ∃ U, Indep U ∧ B ⊆ U ∧ U ⊆ S ∧ Covers U S := by
  obtain ⟨A,a,b⟩ := Matroid.Indep.subset_isBasis_of_subset h (coe_subset.mpr s) (by simp [M])
  have f := S.finite_toSet.subset a.subset
  refine ⟨f.toFinset,?_,?_,?_,?_⟩
  · rw [Indep,f.coe_toFinset]
    exact a.indep
  · exact coe_subset.mp (by rw [f.coe_toFinset];exact b)
  · exact coe_subset.mp (by rw [f.coe_toFinset];exact a.subset)
  intro z m
  rw [over_iff,f.coe_toFinset]
  exact a.subset_closure m

theorem generators (S : Finset ℂ) : ∃ B, Indep B ∧ B ⊆ S ∧ Covers B S := by
  obtain ⟨B,u,_,g,r⟩ := extend_set empty_indep (empty_subset S)
  exact ⟨B,u,g,r⟩

theorem augment (h : Indep B) (c : Covers B S) (T : Finset ℂ) :
    ∃ U, Covers U (S ∪ T) ∧ B ⊆ U ∧ U ⊆ B ∪ T ∧
      ∀ x ∈ U \ B, ¬ Over (S ∪ U.erase x) x := by
  obtain ⟨U,u,b,t,q⟩ := extend_set h (subset_union_left (s₁ := B) (s₂ := T))
  refine ⟨U,(c.mono b).union (fun z m => q z (mem_union_right _ m)),b,t,?_⟩
  intro x m r
  obtain ⟨y,n⟩ := mem_sdiff.mp m
  have d : B ⊆ U.erase x := fun z a =>
    mem_erase.mpr ⟨fun e => n (e ▸ a),b a⟩
  have k := (c.mono d).union (covers_of_subset (Subset.refl _))
  have g : Covers (U.erase x) {x} := Covers.trans (by simpa [Covers] using r) k
  have p : (U.erase x).card < U.card := card_erase_lt_of_mem y
  have v : U ⊆ {x} ∪ U.erase x := by simp [insert_erase y]
  exact p.not_ge (over_card u (Covers.trans (covers_of_subset v)
    (g.union (covers_of_subset (Subset.refl _)))))

assert_kernel_only generators
assert_kernel_only augment
end
end TetraStereo.Clar.Six.Rank
