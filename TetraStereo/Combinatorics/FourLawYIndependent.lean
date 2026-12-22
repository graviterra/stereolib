import TetraStereo.Combinatorics.FourLawYTen

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {n : ℕ} [NeZero n] {x y : Word n} {A B S : Finset (ZMod n)} {f q : Scalar n}

theorem coefficient (h : First x y S) (ha : A.card = 2) (sub : A ∪ B ⊆ S)
    (ab : Disjoint A B) {J : Finset (ZMod n)} (hj : J ∈ B.powersetCard 2)
    (c : Finset (ZMod n) → ℝ) (hf : Order raw 3 f)
    (ex : ∀ u, allUp A (place x u) * pairsum B c (place x u) = f (place x u))
    (ey : ∀ u, allUp A (place y u) * pairsum B c (place y u) = f (place y u)) :
    c J = 0 := by
  obtain ⟨js,jc⟩ := mem_powersetCard.mp hj
  have inc : A ∪ J ⊆ S := (union_subset_union (Subset.refl A) js).trans sub
  have card : (A ∪ J).card = 4 := by
    rw [card_union_of_disjoint (ab.mono_right js),ha,jc]
  let D := S \ (A ∪ J)
  have lt : D.card + 3 < S.card := by
    have e : D.card + (A ∪ J).card = S.card := card_sdiff_add_card_eq_card inc
    omega
  let g := fun w => allUp D w * (allUp A w * pairsum B c w)
  have eq : total g x = total g y := by
    simpa only [total,g,ex,ey] using h.lower lt ((match_order D).mul hf)
  unfold g at eq
  rw [extract,extract,← sub_eq_zero,← sum_sub_distrib] at eq
  rw [sum_eq_single_of_mem J hj] at eq
  · rw [sdiff_union_of_subset inc,← mul_sub] at eq
    exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr h.diff)
  intro K hk ne
  obtain ⟨ks,kc⟩ := mem_powersetCard.mp hk
  have ss : D ∪ (A ∪ K) ⊂ S := by
    refine ⟨union_subset sdiff_subset ((union_subset_union (Subset.refl A) ks).trans sub),?_⟩
    intro big
    apply ne
    symm
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro i hi
    have m := big (inc (mem_union_right A hi))
    rcases mem_union.mp m with left|right
    · exact False.elim ((mem_sdiff.mp left).2 (mem_union_right A hi))
    exact (mem_union.mp right).resolve_left (fun a => disjoint_left.mp ab a (js hi))
  exact sub_eq_zero.mpr (congrArg (c K * ·) (h.agree _ (card_lt_card ss)))

/-- No first discrepancy can contain a dependent family of anchored quartics. -/
def Independent (x : Word n) (A B : Finset (ZMod n)) :=
  ∀ c : Finset (ZMod n) → ℝ, ∀ f, LocalCubic A f →
    (∀ u, allUp A (place x u) * pairsum B c (place x u) = f (place x u)) →
    ∀ J ∈ B.powersetCard 2, c J = 0

theorem necessary (t : Tie6 x y) (h : First x y S) (ha : A.card = 2)
    (sub : A ∪ B ⊆ S) (ab : Disjoint A B) : Independent x A B := by
  intro c f hf ex J hj
  exact coefficient h ha sub ab hj c hf.1 ex (transport t ha hf (pairsum_cost B c) ex)

assert_kernel_only coefficient
assert_kernel_only necessary

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
