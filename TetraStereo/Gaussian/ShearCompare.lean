import TetraStereo.Gaussian.HatLabel

/-!
# Graviterra — a record bound on the dimension of disagreement

A record on a stage subgroup determines the image modulo another subgroup
whenever equal records imply that the difference lies in the other subgroup.
The bound passes to normalized dimensions along any cofinal ultrafilter.
-/

noncomputable section
namespace Graviterra.Shear
open Filter Hat

theorem size_spread_record {A B : Type} (E : Type) [Finite E] [Nontrivial E]
    [AddCommGroup A] [Finite A] [Finite B] (P Q : AddSubgroup A) (record : A → B)
    (det : ∀ x y, x ∈ P → y ∈ P → record x = record y → x-y ∈ Q) :
    size E P - size E ↥(P ⊓ Q) ≤ size E B := by
  rw [← size_cosets]
  let f : (cosets P Q).range → B := fun b => record (b.property.choose : A)
  have hf : Function.Injective f := by
    intro x y he
    refine Subtype.ext (x.property.choose_spec.symm.trans (Eq.trans ?_ y.property.choose_spec))
    exact QuotientAddGroup.eq_iff_sub_mem.mpr
      (det _ _ x.property.choose.property y.property.choose.property he)
  exact size_le _ (Nat.card_le_card_of_injective _ hf)

theorem dim_spread {S : System} {J : Type} [Fintype J]
    (P Q : Label S J) {r : ℝ}
    (h : ∀ᶠ n in atTop, spread P Q n ≤ r) :
    dim P - dim (P ⊓ Q) ≤ r :=
  le_of_tendsto ((dim_tendsto P).sub (dim_tendsto (P ⊓ Q))) (h.filter_mono S.cofinal)

#print axioms size_spread_record
#print axioms dim_spread

end Graviterra.Shear
end
