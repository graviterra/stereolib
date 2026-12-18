import TetraStereo.Combinatorics.UniversalMolClarRepair38
import TetraStereo.Combinatorics.UniversalMolClarPackedTrace

/-! # A minimal menu on the 38-site graph

Take positive Z entries numbered 1 through 4837 in the reversed pivot
order. The last entry is the two-X experiment. Trace replaces slot 0.
-/
namespace TetraStereo.Clar.Patch38
open Finset Columns MvPolynomial Stripe Packed
open scoped Classical
noncomputable section

def menu : Option (Fin 4837) → Form →ₗ[ℝ] ℝ
  | none => (edgeEvent (3:Idx) 4).probability
  | some k => Stripe.sample (pt (outcome trials (k.val + 1)))

theorem complete : Complete G.edge menu := by
  intro f g hf hg obs
  apply repair hf hg _ (obs none)
  apply certificate.selected (e := duo r s) _ loss hf hg
  · intro k pos lt
    change k < 4838 at lt
    have u := obs (some ⟨k-1,by omega⟩)
    simp only [menu,Nat.sub_add_cancel pos] at u
    exact u
  rw [second_key]
  decide +kernel

theorem lower_bound {I : Type*} [Fintype I] {E : I → I → Prop} (c : Chart E)
    {T : Type*} [Fintype T] {L : T → Poly (Sites I) →ₗ[ℝ] ℝ} (ok : Complete E L) :
    Nat.card (Double E) - 1 ≤ Fintype.card T := by
  rw [Nat.card_eq_fintype_card]
  exact ok.lower c

theorem count : Nat.card (Double G.edge) = 4839 := by
  rw [Nat.card_eq_fintype_card]
  exact column_count

theorem least {T : Type*} [Fintype T] {L : T → Form →ₗ[ℝ] ℝ} (ok : Complete G.edge L) :
    4838 ≤ Fintype.card T := by
  have b := lower_bound chart ok
  rw [count] at b
  exact b

theorem size : Fintype.card (Option (Fin 4837)) = 4838 := by simp

assert_kernel_only complete
assert_kernel_only least
end
end TetraStereo.Clar.Patch38
