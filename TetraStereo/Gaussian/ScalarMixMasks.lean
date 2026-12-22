import TetraStereo.Gaussian.ScalarCycleRank

/-!
# Graviterra — splitting an arithmetic label into two groups of copies

On a label invariant under all coordinate selections, each group has
its exact fraction of the rank. A single mask already suffices for
rank additivity.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  (s : Finset I)

theorem complement_sum (x : V I u hu) : mask u hu s x + mask u hu sᶜ x = x := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw,mask_raw,← map_add]
  apply congrArg
  funext n w i
  by_cases h : i ∈ s <;> simp [h]

theorem complement_zero (x : V I u hu) : mask u hu s (mask u hu sᶜ x) = 0 := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw,mask_raw,← (realize (model I u hu)).map_zero]
  apply congrArg
  funext n w i
  by_cases h : i ∈ s <;> simp [h] <;> rfl

theorem mask_twice (x : V I u hu) : mask u hu s (mask u hu s x) = mask u hu s x :=
  inside u hu x (Finset.Subset.refl _)

variable {J : Type} [Fintype J] {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {P : Set (J → V I u hu)}

theorem masked_sum (hp : (ambient (model I u hu)).alg.has P)
    (stable : ∀ v ∈ P, mask u hu sᶜ ∘ v ∈ P) :
    rank P = rank (piece P s) + rank (piece P sᶜ) := by
  have e : part (act (mask u hu s) J) P = piece P sᶜ := by
    apply Subset.antisymm
    · intro v hv
      refine ⟨v,hv.1,?_⟩
      funext j
      have a : mask u hu s (v j) = 0 := congrFun hv.2 j
      simpa only [a,zero_add] using complement_sum u hu s (v j)
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨stable v hv,funext fun j => complement_zero u hu s (v j)⟩
  rw [← e]
  exact nullity (ranks _) (act_has (mask_graph _ _ _)) hp

def fraction (s : Finset I) : ℝ := (s.card : ℝ) / Fintype.card I

omit [DecidableEq I] in
theorem fraction_nonneg : 0 ≤ fraction s := by unfold fraction; positivity

omit [DecidableEq I] in
theorem fraction_le : fraction s ≤ 1 := by
  have h : (s.card : ℝ) ≤ Fintype.card I := Nat.cast_le.mpr (Finset.card_le_univ _)
  exact div_le_one_of_le₀ h (by positivity)

theorem fraction_compl : fraction sᶜ = 1 - fraction s := by
  unfold fraction
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ s),sub_div,div_self (by positivity)]

theorem masked_rank (hp : (ambient (model I u hu)).alg.has P)
    (stable : ∀ e : Selector I, ∀ v ∈ P, frame u hu e ∘ v ∈ P) :
    rank (piece P s) = fraction s * rank P := by
  let j : I := Classical.arbitrary I
  rw [pieces hp stable j,← diagonal_rank hp stable j,fraction,← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

#print axioms complement_sum
#print axioms complement_zero
#print axioms masked_sum
#print axioms fraction_compl
#print axioms masked_rank

end Graviterra.Gaussian.Cycle
end
