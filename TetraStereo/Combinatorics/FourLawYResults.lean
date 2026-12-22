import TetraStereo.Combinatorics.FourLawYIndependent

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {n : ℕ} [NeZero n] {x y : Word n} {A B S : Finset (ZMod n)} {f q : Scalar n}

/-- A seven-set survives when all 21 choices of anchors leave ten
independent quartics. A collision must have a common surviving set. -/
def Survives (x : Word n) (U : Finset (ZMod n)) :=
  ∀ A ⊆ U, A.card = 2 → Independent x A (U \ A)

omit [NeZero n] in
theorem ten (hs : S.card = 7) (sub : A ⊆ S) (ha : A.card = 2) :
    ((S \ A).powersetCard 2).card = 10 := by
  rw [card_powersetCard, card_sdiff_of_subset sub,hs,ha]
  decide

theorem collision (t : Tie6 x y) (bad : x ∉ views y) :
    ∃ U : Finset (ZMod n), U.card = 7 ∧ Survives x U ∧ Survives y U := by
  obtain ⟨D,h,le⟩ := starts t bad
  obtain ⟨U,sub,sz⟩ := le_card_iff_exists_subset_card.mp le
  have tr : Tie6 y x := ⟨t.same.symm,fun e => t.ub (by
    rw [wt_flip,t.same]; rwa [wt_flip] at e),t.eq.symm⟩
  have r : First y x D := ⟨Ne.symm h.diff,fun T a => (h.agree T a).symm⟩
  refine ⟨U,sz,fun I i m => necessary t h m ?_ ?_,fun I i m => necessary tr r m ?_ ?_⟩
  · rwa [union_sdiff_of_subset i]
  · exact disjoint_sdiff_self_right
  · rwa [union_sdiff_of_subset i]
  · exact disjoint_sdiff_self_right

/-- A reference-only sufficient test for every odd length. -/
theorem six (odd : Odd n) (cover : ∀ U : Finset (ZMod n), U.card = 7 → ¬ Survives x U)
    (w : Word n) : parityCounts 6 x = parityCounts 6 w ↔ x ∈ views w := by
  have good {v : Word n} (t : Tie6 x v) : x ∈ views v := by
    by_contra bad
    obtain ⟨U,sz,h,_⟩ := collision t bad
    exact cover U sz h
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun h => view_eq h 6⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with a|a
  · exact good ⟨a,no_tie odd _,eq⟩
  have fy : flip w ∈ views w := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i; simp [flip,step]
  have e := good (v := flip w) ⟨a,no_tie odd _,eq.trans (view_eq fy 6).symm⟩
  exact (cutoff (n := n) (k := orderAt n)).mp le_rfl x w
    ((view_eq e _).trans (view_eq fy _))

assert_kernel_only ten
assert_kernel_only collision
assert_kernel_only six
#print axioms collision
#print axioms six

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
