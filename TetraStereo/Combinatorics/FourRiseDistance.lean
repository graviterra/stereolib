import TetraStereo.Combinatorics.FourRiseExample

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

namespace Chart
variable {r n : ℕ} (C : Chart r n)

theorem opposite (i : Fin r) : C.site false i false = -C.probe i := by
  apply C.inj
  intro j
  rw [map_neg,probe,coord,coord,rowVec,rowVec]
  split_ifs <;> simp [signAt,other]

theorem distinct_probe (i j : Fin r) : C.probe i ≠ C.site false j false := by
  intro e
  have h := C.block_site false i true
  unfold probe at e
  rw [e] at h
  have a := C.disjoint h (C.block_site _ _ _)
  subst j
  have t := congrArg (C.π i) e
  rw [at_self,at_self] at t
  exact C.signs i t

variable [NeZero n]

theorem minus_two (a : ZMod n) (d : (ZMod n)ˣ) :
    2 ≤ (ones (C.word false) \ ones (step a d (C.word true))).card := by
  obtain ⟨i,hi⟩ := not_forall.mp (C.absent a d)
  obtain ⟨j,hj⟩ := not_forall.mp (C.absent a (-d))
  have two : ({C.probe i,C.site false j false} : Finset (ZMod n)).card = 2 := by
    simp [C.distinct_probe]
  rw [← two]
  apply card_le_card
  intro s hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl
  · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,C.enabled _ _ _⟩,
      fun q => hi (mem_filter.mp q).2⟩
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,C.enabled _ _ _⟩,?_⟩
  intro h
  have t := (mem_filter.mp h).2
  rw [step,opposite,neg_mul] at t
  exact hj (by simpa only [Units.val_neg,mul_neg] using t)

theorem hamming (w v : ZMod n → Bool) :
    errors w v = (ones w \ ones v).card + (ones v \ ones w).card := by
  have U : univ.filter (fun i => w i ≠ v i) =
      (ones w \ ones v) ∪ (ones v \ ones w) := by
    ext i; cases a : w i <;> cases b : v i <;> simp [ones,a,b]
  have dis : Disjoint (ones w \ ones v) (ones v \ ones w) := by
    exact disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 (mem_sdiff.mp t).1
  rw [errors,U,card_union_of_disjoint dis]

theorem min_distance (big : 4*r+4 ≤ n) {z : ZMod n → Bool} (h : z ∈ views (C.word true)) :
    4 ≤ errors (C.word false) z := by
  rw [hamming]
  obtain ⟨a,d,rfl|rfl⟩ := has_view.mp h
  · have e : (ones (step a d (C.word true))).card = (ones (C.word false)).card := by
      apply Nat.cast_injective (R := ℝ)
      rw [← wt_card,wt_step,wt_card,size,size]
    rw [card_sdiff_comm e]
    have := C.minus_two a d
    omega
  have t := wt_flip (step a d (C.word true))
  rw [wt_step,wt_card,wt_card,size] at t
  have eq : (ones (flip (step a d (C.word true)))).card + 2*r = n := by
    exact_mod_cast (eq_sub_iff_add_eq.mp t)
  have le := card_le_card_sdiff_add_card (s := ones (flip (step a d (C.word true))))
    (t := ones (C.word false))
  rw [size] at le
  omega

theorem on_last (u : Bool) :
    (ones (C.word u) \ ones (C.word (!u))).card ≤ 2 := by
  have a : ones (C.word u) \ ones (C.word (!u)) ⊆
      univ.image (fun b => C.site u C.last b) := by
    intro x hx
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hx
    obtain ⟨i,b,rfl⟩ := (C.mem _ _).mp (mem_filter.mp mem).2
    by_cases t : i = C.last
    · subst i; exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
    have eq : C.site u i b = C.site (!u) i b := by
      apply C.inj
      intro j
      simp only [coord,rowVec,other,t,and_false,if_false]
    exact (ne (mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact C.enabled _ _ _⟩)).elim
  exact (card_le_card a).trans (card_image_le.trans (by simp))

theorem distance (big : 4*r+4 ≤ n) : errors (C.word false) (C.word true) = 4 := by
  apply le_antisymm _ (C.min_distance big (self_mem _))
  rw [hamming]
  exact Nat.add_le_add (C.on_last false) (C.on_last true)

assert_kernel_only min_distance
assert_kernel_only distance

end Chart

end Rise

end
end TetraStereo.Four
