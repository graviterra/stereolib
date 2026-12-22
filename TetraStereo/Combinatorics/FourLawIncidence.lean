import TetraStereo.Combinatorics.FourLawTop

/-!
# Injectivity of the inclusion matrix before the middle level

Subtract the equations obtained by adjoining x and y to the same set.
The difference satisfies the same incidence relation one level lower
on a ground set with x and y removed.
-/

namespace TetraStereo.Four.TopDegree
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α : Type*} [DecidableEq α]

/-- Isolate the face obtained by deleting the newly added point. -/
private theorem isolate (f : Finset α → ℝ) {S : Finset α} {x : α} (hx : x ∉ S)
    (h : ∑ a ∈ insert x S, f ((insert x S).erase a) = 0) :
    ∑ a ∈ S, f (insert x (S.erase a)) = -f S := by
  rw [sum_insert hx, erase_insert hx] at h
  have e : (∑ a ∈ S, f ((insert x S).erase a)) =
      ∑ a ∈ S, f (insert x (S.erase a)) := by
    refine sum_congr rfl fun a ha => ?_
    rw [erase_insert_of_ne (show x ≠ a from fun hxa => hx (hxa.symm ▸ ha))]
  rw [e] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The ground set may be a proper subset of the ambient type. -/
theorem inject_up_on (t : ℕ) (A : Finset α) (f : Finset α → ℝ)
    (small : 2 * t < A.card)
    (eq : ∀ S : Finset α, S ⊆ A → S.card = t + 1 → ∑ a ∈ S, f (S.erase a) = 0) :
    ∀ T : Finset α, T ⊆ A → T.card = t → f T = 0 := by
  induction t generalizing A f with
  | zero =>
    intro T _ ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    rw [card_eq_zero.mp ht]
    simpa using eq {x} (singleton_subset_iff.mpr hx) (by simp)
  | succ t ih =>
    intro T hT ht
    obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card (show T.card < A.card by omega)
    have swap (y : α) (hy : y ∈ T) : f (insert x (T.erase y)) = f T := by
      let B := (A.erase x).erase y
      let g := fun U : Finset α => f (insert x U) - f (insert y U)
      have yx : y ≠ x := fun e => nx (e ▸ hy)
      have ym : y ∈ A.erase x := mem_erase.mpr ⟨yx, hT hy⟩
      have sm : 2 * t < B.card := by
        unfold B
        rw [card_erase_of_mem ym, card_erase_of_mem hx]
        omega
      have geq (S : Finset α) (hS : S ⊆ B) (hs : S.card = t + 1) :
          ∑ a ∈ S, g (S.erase a) = 0 := by
        have sx : x ∉ S := fun a => (mem_erase.mp (mem_erase.mp (hS a)).2).1 rfl
        have sy : y ∉ S := fun a => (mem_erase.mp (hS a)).1 rfl
        have sub : S ⊆ A := by
          intro z hz
          exact (mem_erase.mp (mem_erase.mp (hS hz)).2).2
        have ex := isolate f sx (eq (insert x S) (insert_subset_iff.mpr ⟨hx,sub⟩)
          (by rw [card_insert_of_notMem sx, hs]))
        have ey := isolate f sy (eq (insert y S) (insert_subset_iff.mpr ⟨hT hy,sub⟩)
          (by rw [card_insert_of_notMem sy, hs]))
        unfold g
        rw [sum_sub_distrib, ex, ey, sub_self]
      have sub : T.erase y ⊆ B := by
        intro z hz
        obtain ⟨zy,zt⟩ := mem_erase.mp hz
        exact mem_erase.mpr ⟨zy,mem_erase.mpr ⟨fun e => nx (e ▸ zt), hT zt⟩⟩
      have diff := ih B g sm geq (T.erase y) sub (by rw [card_erase_of_mem hy, ht]; omega)
      unfold g at diff
      rw [insert_erase hy] at diff
      exact sub_eq_zero.mp diff
    have h := isolate f nx (eq (insert x T) (insert_subset_iff.mpr ⟨hx,hT⟩)
      (by rw [card_insert_of_notMem nx, ht]))
    rw [sum_congr rfl swap, sum_const, nsmul_eq_mul] at h
    have prod : ((T.card : ℝ) + 1) * f T = 0 := by
      rw [add_mul, one_mul, h, neg_add_cancel]
    exact (mul_eq_zero.mp prod).resolve_left (by positivity)

/-- A real function on t-sets is determined by its sums over the t-faces
of all (t+1)-sets whenever twice t is strictly below the universe size. -/
theorem inject_up [Fintype α] {t : ℕ} (f : Finset α → ℝ)
    (small : 2 * t < Fintype.card α)
    (eq : ∀ S : Finset α, S.card = t + 1 → ∑ a ∈ S, f (S.erase a) = 0) :
    ∀ T : Finset α, T.card = t → f T = 0 :=
  fun T h => inject_up_on t univ f (by rwa [card_univ]) (fun S _ => eq S)
    T (subset_univ T) h

assert_kernel_only inject_up_on
assert_kernel_only inject_up
#print axioms inject_up

end
end TetraStereo.Four.TopDegree
