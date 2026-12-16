import TetraStereo.Combinatorics.FourRiseScaled

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

namespace Chart
variable {r n : ℕ} (C : Chart r n)

open Spacing
variable [NeZero n] {m : ℕ} [NeZero m]

theorem spacing_errors (m : ℕ) [NeZero m] (x y : ZMod n → Bool) :
    errors (sparse m x) (sparse m y) = errors x y := by
  have eq : univ.filter (fun i => sparse m x i ≠ sparse m y i) =
      (univ.filter (fun j => x j ≠ y j)).image (embed m) := by
    ext i
    rw [mem_filter,and_iff_right (mem_univ _),mem_image]
    constructor
    · intro h
      by_cases t : ∃ j : ZMod n, embed m j = i
      · obtain ⟨j,rfl⟩ := t
        rw [inside,inside] at h
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
      rw [sparse,sparse,dif_neg t,dif_neg t] at h
      exact (h rfl).elim
    rintro ⟨j,a,rfl⟩
    rw [inside,inside]
    exact (mem_filter.mp a).2
  rw [errors,eq,card_image_of_injective _ (inject m),errors]

theorem spaced_min (big : 4*r+4 ≤ n) {z : ZMod (m*n) → Bool}
    (h : z ∈ views (C.spaced m true)) : 4 ≤ errors (C.spaced m false) z := by
  obtain ⟨b,d,rfl|rfl⟩ := has_view.mp h
  · by_cases e : ∃ a : ZMod n, embed m a = b
    · obtain ⟨a,rfl⟩ := e
      rw [spaced,spaced,← equivariant,spacing_errors]
      exact C.min_distance big (has_view.mpr ⟨a,_,Or.inl rfl⟩)
    have dis : ones (C.spaced m false) ⊆
        univ.filter (fun j => C.spaced m false j ≠ step b d (C.spaced m true) j) := by
      intro j hj
      have hj' := (mem_filter.mp hj).2
      obtain ⟨i,rfl⟩ := positive hj'
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro eq
      have t : sparse m (C.word true) (b+embed m i*d.val) = true := eq.symm.trans hj'
      obtain ⟨k,hk⟩ := positive t
      let c := k-i*(ZMod.unitsMap (dvd_mul_left n m) d).val
      have u := reduce d c i
      unfold c at u
      rw [sub_add_cancel,hk] at u
      exact e ⟨c,(add_right_cancel u).symm⟩
    have l := card_le_card dis
    rw [spaced,same_size,size] at l
    exact le_trans (by have := C.many;omega : 4 ≤ 2*r) l
  rw [hamming]
  have t := wt_flip (step b d (C.spaced m true))
  rw [wt_step,wt_card,wt_card,spaced,same_size,size] at t
  have eq : (ones (flip (step b d (C.spaced m true)))).card + 2*r = m*n := by
    exact_mod_cast (eq_sub_iff_add_eq.mp t)
  have le := card_le_card_sdiff_add_card (s := ones (flip (step b d (C.spaced m true))))
    (t := ones (C.spaced m false))
  rw [show (ones (C.spaced m false)).card = 2*r by rw [spaced,same_size,size]] at le
  have := Nat.le_mul_of_pos_left n (NeZero.pos m)
  omega

theorem scaled_level (big : 4*r+4 ≤ n) (e : Even (r+1)) :
    Level (r+1) (C.spaced m false) (C.spaced m true) := by
  refine ⟨C.scaled_threshold e (by omega) le_rfl,?_,?_,?_,fun _ => C.spaced_min big⟩
  · rw [spaced,same_size,size,Nat.add_sub_cancel]
  · rw [spaced,same_size,size,Nat.add_sub_cancel]
  rw [spaced,spaced,spacing_errors,C.distance big]

assert_kernel_only scaled_level

end Chart

end Rise

end
end TetraStereo.Four
