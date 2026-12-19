import TetraStereo.Combinatorics.UniversalRingNetworkQuinolThreshold

/-!
# Two different exchange symmetries suffice for arbitrary observations

The entries may be distances, contact indicators or other scalar
observations indexed by ordered pairs. The result requires no ideal
coordinates or length equalities. The isotope tests refer to the same
constitutional graph throughout.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

variable {X : Set (Table Site)} {E F : Table Site} {g : Perm Site}

def SameSide (E : Table Site) := B ∈ mask E ∧ AB ∉ mask E
def Opposite (E : Table Site) := AB ∈ mask E ∧ B ∉ mask E

theorem exchange_test (a : SameSide E) (b : Opposite F) (u : g ∈ K)
    (m : Marking Site) (hm : Marks Bond m) :
    common m (register E F g) ↔ Allowed m g := by
  constructor
  · rintro ⟨k,v,t⟩
    have e := match_iff.mp (show relabel k E = relabel g E from t _ (mem_insert _ _))
    have f := match_iff.mp (show relabel k F = relabel g F from
      t _ (mem_insert_of_mem _ (mem_singleton _)))
    rcases (candidates_iff _).mp (K.mul_mem (in_K hm v) (K.inv_mem u)) with h|h|h|h
    · rwa [← mul_inv_eq_one.mp h]
    · have j : A ∈ mask E := h ▸ e
      exfalso
      apply a.2
      change Preserved _ _
      rw [← relabel_iff,AB,← relabel_mul,(relabel_iff _ _).mpr j,(relabel_iff _ _).mpr a.1]
    · exact (b.2 (h ▸ f)).elim
    exact (a.2 (h ▸ e)).elim
  intro v
  refine ⟨g,v,?_⟩
  rintro i (rfl|t)
  · rfl
  rw [mem_singleton_iff] at t
  rw [t]

theorem exchange_window (closed : Closed X)
    (sides : ∀ W ∈ X, SameSide W ∨ Opposite W) :
    concordant X (orbit (ink false)) (orbit (ink true)) ∧
    ¬ OrdinaryIdentifies Bond refPose X ∧
    (∀ W ∈ X, ¬ JointIdentifies Bond refPose (shape W)) ∧
    (JointIdentifies Bond refPose X ↔
      (∃ W ∈ X, SameSide W) ∧ (∃ W ∈ X, Opposite W)) := by
  have c (W) (w : W ∈ X) : B ∈ mask W ∨ AB ∈ mask W :=
    (sides W w).imp And.left And.left
  have sep := indistinguishable c
  refine ⟨sep,fun h => isotope_difference (h _ _ (ink_marks false) (ink_marks true) sep),
    fun _ w => single_fails (c _ w),?_⟩
  constructor
  · intro j
    have diff : ¬ ((∀ W ∈ X, B ∈ mask W) ∨ (∀ W ∈ X, AB ∈ mask W)) :=
      fun o => isotope_difference (j _ _ (ink_marks false) (ink_marks true)
        fun _ _ sub => masked_joint o sub)
    push Not at diff
    obtain ⟨⟨F,f,b⟩,⟨E,e,a⟩⟩ := diff
    exact ⟨⟨E,e,(c E e).resolve_right a,a⟩,⟨F,f,(c F f).resolve_left b,b⟩⟩
  rintro ⟨⟨E,e,u⟩,⟨F,f,v⟩⟩ m n hm hn same
  ext g
  rw [perm_iff _ hm,perm_iff _ hn]
  by_cases k : g ∈ K
  · have inc : register E F g ⊆ X ×ˢ X := by
      rintro i (rfl|w)
      · exact ⟨e,closed E e g k⟩
      rw [mem_singleton_iff] at w
      rw [w]
      exact ⟨f,closed F f g k⟩
    rw [← exchange_test u v k m hm,← exchange_test u v k n hn]
    exact same _ ((finite_singleton _).insert _) inc
  exact iff_of_false (fun w => k (in_K hm w)) (fun w => k (in_K hn w))

assert_kernel_only exchange_test
assert_kernel_only exchange_window

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
