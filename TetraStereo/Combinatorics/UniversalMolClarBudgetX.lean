import TetraStereo.Combinatorics.UniversalMolClarOneFlip

/-! # The number of X sites in a joint outcome

For a downward closed cost constraint, positive X outcomes suffice.
Switching a single site from Z to X never refines the Z table.
-/
namespace TetraStereo.Clar.Stripe
open Finset Columns MvPolynomial Function
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {n : ℕ}
  {f g : Poly (Sites I)} {y : Sites I → ℂ}

def Through (n : ℕ) (f g : Poly (Sites I)) :=
  ∀ w : Event I, w.cost ≤ n → w.probability f = w.probability g

theorem signed (obs : ∀ y, (∀ j, y j ∈ grid) → weight y ≤ n → eval y f = eval y g)
    (L : List (Sites I)) (gr : ∀ j, y j ∈ grid) (k : weight y ≤ n)
    (nd : L.Nodup) (ok : ∀ i ∈ L, y i = 0) : read L y f = read L y g := by
  induction L generalizing y with
  | nil => exact congrArg Complex.re (obs y gr k)
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    have eq (c : ℂ) (hc : c ∈ grid) : read L (update y i c) f = read L (update y i c) g := by
      by_cases zero : c = 0
      · have h : c = y i := zero.trans (ok i (by simp)).symm
        rw [h,update_eq_self]
        exact ih gr k nd.2 (fun j hj => ok j (List.mem_cons_of_mem _ hj))
      apply ih
      · intro j
        by_cases e : j = i
        · rwa [e,update_self]
        rw [update_of_ne e]; exact gr j
      · apply le_trans _ k
        apply card_le_card
        intro j hj
        by_cases e : j = i
        · rw [e]; exact mem_filter.mpr ⟨mem_univ _,ok _ (by simp)⟩
        simpa only [mem_filter,update_of_ne e] using hj
      · exact nd.2
      intro j hj
      by_cases e : j = i
      · exact False.elim (nd.1 (e ▸ hj))
      rw [update_of_ne e];exact ok j (List.mem_cons_of_mem _ hj)
    simp only [read,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,
      eq 1 (by simp [grid]),eq (-1) (by simp [grid]),eq 0 (by simp [grid])]

theorem through_iff (hf : PhysicalData E f) (hg : PhysicalData E g) :
    Through n f g ↔ ∀ y, (∀ j, y j ∈ grid) → weight y ≤ n → eval y f = eval y g := by
  constructor
  · intro h y hy k
    let w : Event I := ⟨y,hy,[],by simp,by simp⟩
    exact (positive_iff hf hg w rfl).mp (h w k)
  · intro h w k
    rw [Event.probability,LinearMap.smul_apply,LinearMap.smul_apply,signed h w.neg w.grid k w.nd w.valid]

theorem one_iff (hf : PhysicalData E f) (hg : PhysicalData E g) :
    Through 1 f g ↔ ∀ z, sample (pt z) f = sample (pt z) g := by
  rw [through_iff hf hg]
  constructor
  · intro k z
    exact congrArg Complex.re (k (pt z) (point_grid z)
      (by simp [weight,pt,show ∀ i, (if z i then (1:ℂ) else -1) ≠ 0 by intro i;split <;> simp]))
  intro h y hy n
  exact one hf.generated hg.generated (fun z => (hf.re _ (point_grid z)).symm.trans
    ((congrArg Complex.ofReal (h z)).trans (hg.re _ (point_grid z)))) hy n

assert_kernel_only through_iff
assert_kernel_only one_iff
end
end TetraStereo.Clar.Stripe
