import TetraStereo.Combinatorics.UniversalMolClarPhysicalProducts
import TetraStereo.Combinatorics.UniversalMolClarStripeMinimum

/-! # Laboratory versions of panel completeness and its lower bound

The cost counts reported probabilities. The theorem permits
a different spin mask and setting for every marginal entry.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section
variable {I T : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}

def Complete (E : I → I → Prop) (L : T → Obs (Bits I)) :=
  ∀ (r s) (A : Ens (Bits I) r) (B : Ens (Bits I) s),
    Support.Drawn E A → read A eye = 1 → Support.Drawn E B → read B eye = 1 →
    (∀ i, read A (L i) = read B (L i)) → Tables A B

theorem translated (c : Chart E) {L : T → Obs (Bits I)} {F : T → Poly (Sites I) →ₗ[ℝ] ℝ}
    (d : ∀ (r) (A : Ens (Bits I) r) (i : T), read A (L i) = (F i (portrait A) : ℂ)) :
    Complete E L ↔ Stripe.Complete E F := by
  constructor
  · intro h p q hp hq k
    obtain ⟨r,A,ha,ma,rfl⟩ := realizes hp
    obtain ⟨s,B,hb,mb,rfl⟩ := realizes hq
    apply (tables_iff c ha ma hb mb).mp
    apply h _ _ _ _ ha ma hb mb
    intro i
    rw [d,d,k]
  · intro h _ _ A B ha ma hb mb k
    apply (tables_iff c ha ma hb mb).mpr
    apply h _ _ (represented ha ma) (represented hb mb)
    intro i
    exact Complex.ofReal_injective ((d _ _ i).symm.trans ((k i).trans (d _ _ i)))

theorem panel (c : Chart E) (w : T → Stripe.Event I) :
    Complete E (fun i => effect (setting (axes (w i)) (outcome (w i)))) ↔
    Stripe.Complete E (fun i => (w i).probability) :=
  translated c (fun _ A i => event A (w i))

theorem partial_panel (c : Chart E) (S : T → Finset (Sites I)) (a z : T → Bits I) :
    Complete E (fun i => marginal (S i) (a i) (z i)) ↔
    Stripe.Complete E (fun i => partialLaw (S i) (a i) (z i)) :=
  translated c (fun _ A i => partial_read A (S i) (a i) (z i))

theorem real_panel (c : Chart E) (W : T → Row (Sites I)) (h : ∀ i, IsReal (W i)) :
    Complete E (fun i => effect (W i)) ↔
    Stripe.Complete E (fun i => Product.probability (lab (W i))) :=
  translated c (fun _ A i => real_read A (h i))

omit [DecidableEq I] in
theorem cardinal (c : Chart E) :
    ∃ W : Finset (Stripe.Event I), W.card = Nat.card (Columns.Double E) - 1 ∧
      (∀ w ∈ W, Stripe.FixedLeft c w) ∧ Stripe.Complete E (fun w : ↥W => w.val.probability) := by
  rw [Nat.card_eq_fintype_card]
  exact (Stripe.minimum c).1

theorem attains (c : Chart E) :
    ∃ W : Finset (Stripe.Event I), W.card = Nat.card (Columns.Double E) - 1 ∧
      (∀ w ∈ W, Stripe.FixedLeft c w) ∧
      Complete E (fun w : ↥W => effect (setting (axes w.val) (outcome w.val))) := by
  obtain ⟨W,n,f,h⟩ := cardinal c
  exact ⟨W,n,f,(panel c (fun w : ↥W => w.val)).mpr h⟩

variable [Fintype T]

omit [DecidableEq I] in
theorem lower (c : Chart E) {F : T → Poly (Sites I) →ₗ[ℝ] ℝ} (h : Stripe.Complete E F) :
    Nat.card (Columns.Double E) - 1 ≤ Fintype.card T := by
  rw [Nat.card_eq_fintype_card]
  exact h.lower c

theorem marginal_lower (c : Chart E) (S : T → Finset (Sites I)) (a z : T → Bits I)
    (h : Complete E (fun i => marginal (S i) (a i) (z i))) :
    Nat.card (Columns.Double E) - 1 ≤ Fintype.card T :=
  lower c ((partial_panel c S a z).mp h)

theorem real_lower (c : Chart E) (W : T → Row (Sites I)) (p : ∀ i, IsReal (W i))
    (h : Complete E (fun i => effect (W i))) :
    Nat.card (Columns.Double E) - 1 ≤ Fintype.card T :=
  lower c ((real_panel c W p).mp h)

assert_kernel_only panel
assert_kernel_only partial_panel
assert_kernel_only real_panel
assert_kernel_only attains
assert_kernel_only marginal_lower
assert_kernel_only real_lower
end
end TetraStereo.Clar.Physical
