import TetraStereo.Combinatorics.UniversalMolClarPackedCheck
import TetraStereo.Combinatorics.UniversalMolClarCircuit
import TetraStereo.Combinatorics.UniversalMolClarStripeCollision

/-! # The one-dimensional loss on 38 sites

Two different spanning loops have identical binary columns.
Deleting the second leaves independent columns by the decoder.
-/
namespace TetraStereo.Clar
open Matching Columns Equiv
open scoped Classical
noncomputable section

theorem Matching.walk {I : Type*} {E : I → I → Prop} (p q : Drawing E)
    {n : ℕ} (w : Fin (n+1) → I) (onto : ∀ i, ∃ j, w j = i)
    (step : ∀ i : Fin n, p.val (w i.succ) = q.val (w i.castSucc)) : Spanning p q := by
  intro B h i j
  have f (k : Fin (n+1)) : B (w k) ↔ B (w 0) := by
    induction k using Fin.induction with
    | zero => rfl
    | succ l ih =>
      have u := h (w l.castSucc)
      rw [←step l,p.val.symm_apply_apply] at u
      exact u.trans ih
  obtain ⟨r,rfl⟩ := onto i
  obtain ⟨s,rfl⟩ := onto j
  exact (f r).trans (f s).symm

namespace Patch38
abbrev Draw := Drawing G.edge
def p : Draw := ⟨P,allowedP⟩
def q : Draw := ⟨Q,allowedQ⟩
def r : Draw := ⟨R,allowedR⟩
def s : Draw := ⟨S,allowedS⟩
def u : Draw := ⟨U,allowedU⟩
def v : Draw := ⟨V,allowedV⟩

theorem pq : Spanning p q :=
  walk p q (n := 18) ![0,1,5,10,15,14,9,4,8,7,12,13,18,17,16,11,6,2,3]
    (by decide +kernel) (by decide +kernel)

theorem rs : Spanning r s :=
  walk r s (n := 18) ![0,1,5,10,15,14,18,17,16,11,6,2,7,12,13,8,9,4,3]
    (by decide +kernel) (by decide +kernel)

theorem first_key : Masks.key (duo p q) = Masks.both P Q := Masks.key_eq.mpr rfl
theorem second_key : Masks.key (duo r s) = Masks.both R S := Masks.key_eq.mpr rfl

theorem loss : SingleLoss (duo p q) (duo r s) := by
  apply certificate.loss _ _ (pq.same rs)
  · rw [second_key]
    decide +kernel
  · intro e
    have k := congrArg Masks.key e
    rw [first_key,second_key] at k
    exact (by decide +kernel : Masks.both P Q ≠ Masks.both R S) k

theorem separated : ¬Ear.Coincide G.edge := Stripe.collision chart loss.ne loss.same

assert_kernel_only loss
assert_kernel_only separated
end Patch38
end
end TetraStereo.Clar
