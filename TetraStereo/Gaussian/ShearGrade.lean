import TetraStereo.Gaussian.ShearPairs
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Graviterra — a leading-degree comparison over finite abelian groups

Allow arbitrary torsion. For a homogeneous endomorphism A of degree d, select
one input for each output independently in each grade. Adding lower-degree
terms to A is injective on the selected inputs by descending induction. Hence
the lower-degree terms cannot reduce the image size.
-/

noncomputable section
namespace Graviterra.Shear

/-- A family of independent grade coordinates, supported below h. We need
only simultaneous prescription of the coordinates, not idempotence. -/
structure Grading (V : Type*) [AddCommGroup V] (h : ℕ) where
  pr : ℕ → AddMonoid.End V
  high : ∀ i, h ≤ i → ∀ x, pr i x = 0
  joint : ∀ x y, (∀ i, pr i x = pr i y) → x = y
  fill : ∀ f : ℕ → V, ∃ x, ∀ i, pr i x = pr i (f i)

namespace Grading
variable {V : Type*} [AddCommGroup V] {h d : ℕ} (G : Grading V h)

structure Homogeneous (A : AddMonoid.End V) (d : ℕ) : Prop where
  up : ∀ i x, G.pr (i+d) (A x) = A (G.pr i x)
  low : ∀ i, i < d → ∀ x, G.pr i (A x) = 0

/-- The readout in grade i+d uses only inputs strictly above grade i. -/
def Lower (C : AddMonoid.End V) (d : ℕ) : Prop :=
  ∀ i x y, (∀ j, i < j → G.pr j x = G.pr j y) →
    G.pr (i+d) (C x) = G.pr (i+d) (C y)

variable {G} {A C : AddMonoid.End V}

/-- Independent preimage choices in each grade. -/
theorem select (ha : G.Homogeneous A d) :
    ∃ s : A.range → V,
      (∀ z i, A (G.pr i (s z)) = G.pr (i+d) z.val) ∧
      ∀ z w i, G.pr (i+d) z.val = G.pr (i+d) w.val → G.pr i (s z) = G.pr i (s w) := by
  classical
  let pick (i : ℕ) (y : V) := if h : ∃ x, A (G.pr i x) = y then h.choose else 0
  choose s hs using fun z : A.range => G.fill (fun i => pick i (G.pr (i+d) z.val))
  refine ⟨s,?_,fun z w i he => ?_⟩
  · intro z i
    let y := G.pr (i+d) z.val
    have hy : ∃ x, A (G.pr i x) = y := by
      obtain ⟨x,hx⟩ := z.property
      exact ⟨x, (ha.up i x).symm.trans (congrArg (G.pr (i+d)) hx)⟩
    rw [hs]
    exact (show A (G.pr i (pick i y)) = y by simp only [pick, dif_pos hy, hy.choose_spec])
  rw [hs, hs, he]

theorem image_le [Finite V] (ha : G.Homogeneous A d) (hc : G.Lower C d) :
    Nat.card A.range ≤ Nat.card (A+C).range := by
  obtain ⟨s,hs,he⟩ := select ha
  let f : A.range → (A+C).range := fun z => ⟨(A+C) (s z),s z,rfl⟩
  have hf : Function.Injective f := by
    intro z w e
    have e' : A (s z) + C (s z) = A (s w) + C (s w) := congrArg Subtype.val e
    have equal (k i : ℕ) (hi : h ≤ i+k) : G.pr i (s z) = G.pr i (s w) := by
      induction k generalizing i with
      | zero => rw [G.high i hi, G.high i hi]
      | succ k ih =>
        have hd := hc i (s z) (s w) (fun j hj => ih j (by omega))
        have eq := congrArg (G.pr (i+d)) e'
        rw [map_add,map_add,hd,add_left_inj,ha.up,ha.up,hs,hs] at eq
        exact he _ _ _ eq
    apply Subtype.ext
    apply G.joint
    intro j
    by_cases hl : j < d
    · obtain ⟨x,hx⟩ := z.property
      obtain ⟨y,hy⟩ := w.property
      rw [← hx,← hy,ha.low _ hl,ha.low _ hl]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hl)
    rw [← hs,← hs,equal h i (by omega)]
  exact Nat.card_le_card_of_injective f hf

theorem card_map [Finite V] (D : AddMonoid.End V) :
    Nat.card V = Nat.card D.range * null D := by
  rw [null,← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange D).toEquiv]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup D.ker

theorem null_le [Finite V] (ha : G.Homogeneous A d) (hc : G.Lower C d) :
    null (A+C) ≤ null A := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := A.range))
  rw [← card_map A, card_map (A+C)]
  exact Nat.mul_le_mul_right _ (image_le ha hc)

#print axioms select
#print axioms image_le
#print axioms null_le

end Grading
end Graviterra.Shear
end
