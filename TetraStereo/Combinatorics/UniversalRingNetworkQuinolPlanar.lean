import TetraStereo.Combinatorics.UniversalRingNetworkQuinolRecovery

/-!
# The two planar hydroquinone conformers suffice, and one never does

The examples with labels on 1,4 or on 2,6 agree on all separate
questions. A shared match for exchanging ends distinguishes them.
The result ranges over all planar hydroxyl positions in this model.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

variable {E : Table Site} {g : Perm Site}

def Planar : Set (Table Site) := {E | ∃ y, Circle y 0 ∧ T y 0 = E}

theorem planar_sub : Planar ⊆ States := by
  rintro _ ⟨y,h,rfl⟩
  exact ⟨y,0,h,rfl⟩

theorem planar_closed : Closed Planar := by
  rintro _ ⟨y,h,rfl⟩ g k
  rcases (candidates_iff _).mp k with rfl|rfl|rfl|rfl
  · exact ⟨y,h,rfl⟩
  · exact ⟨-y,fun i => by simpa only [Pi.neg_apply,neg_sq] using h i,(turnA y 0).symm⟩
  · exact ⟨rev y,fun i => h (!i),(turnB y 0).symm⟩
  exact ⟨-rev y,fun i => by simp only [rev,Pi.neg_apply,neg_sq]; exact h (!i),(turnAB y 0).symm⟩

theorem cis_mem : cis ∈ Planar := ⟨_,cis_circle,rfl⟩
theorem trans_mem : trans ∈ Planar := ⟨_,trans_circle,rfl⟩

/-- There are exactly two families up to constitutional symmetry.
End exchange does not carry one conformer to the other. -/
theorem planar_two : Planar = shape cis ∪ shape trans ∧ Disjoint (shape cis) (shape trans) := by
  have ka : A ∈ K := (candidates_iff _).mpr (.inr (.inl rfl))
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨y,h,rfl⟩
      have signs (i : Bool) : y i = amp ∨ y i = -amp := by
        apply sq_eq_sq_iff_eq_or_eq_neg.mp
        simpa [amp_sq] using h i
      rcases signs false with l|l <;> rcases signs true with r|r
      · left
        rw [show y = sameY amp by funext i; cases i <;> assumption]
        exact shape_self _
      · right
        rw [show y = -oppositeY amp by funext i; cases i <;> simp [oppositeY,l,r]]
        exact ⟨A,ka,turnA _ _⟩
      · right
        rw [show y = oppositeY amp by funext i; cases i <;> assumption]
        exact shape_self _
      left
      rw [show y = -sameY amp by funext i; cases i <;> assumption]
      exact ⟨A,ka,turnA _ _⟩
    rintro _ (⟨g,k,rfl⟩|⟨g,k,rfl⟩)
    · exact planar_closed _ cis_mem g k
    exact planar_closed _ trans_mem g k
  rw [Set.disjoint_left]
  rintro _ e ⟨g,h,rfl⟩
  have kb := (candidates_iff B).mpr (.inr (.inr (.inl rfl)))
  have t := mask_conjugate kb cis_mask.2.1 _ e
  apply trans_mask.2.1
  apply mask_conjugate kb t
  exact ⟨g⁻¹,K.inv_mem h,by change relabel g⁻¹ (relabel g trans) = _; rw [relabel_mul,mul_inv_cancel]; rfl⟩

theorem either (e : E ∈ Planar) : B ∈ mask E ∨ AB ∈ mask E := by
  obtain ⟨y,h,rfl⟩ := e
  exact (pair_iff h).mpr ((height_iff h).mpr rfl)

theorem single_fails (s : B ∈ mask E ∨ AB ∈ mask E) :
    ¬ JointIdentifies Bond refPose (shape E) := by
  have fixed : (∀ F ∈ shape E, B ∈ mask F) ∨ (∀ F ∈ shape E, AB ∈ mask F) := by
    rcases s with u|u
    · exact .inl (mask_conjugate ((candidates_iff B).mpr (.inr (.inr (.inl rfl)))) u)
    exact .inr (mask_conjugate ((candidates_iff AB).mpr (.inr (.inr (.inr rfl)))) u)
  exact fun h => isotope_difference
    (h _ _ (ink_marks false) (ink_marks true) fun _ _ sub => masked_joint fixed sub)

theorem cis_trans_solve (k : g ∈ K) (m : Marking Site) (hm : Marks Bond m) :
    common m (register cis trans g) ↔ Allowed m g := by
  have s := pair_solve (planar_sub trans_mem) trans_mask.2.1 cis_mask.2.2 k m hm
  rwa [register,Set.pair_comm,← show register trans cis g =
    {(trans,relabel g trans),(cis,relabel g cis)} from rfl]

theorem sharp :
    concordant Planar (orbit (ink false)) (orbit (ink true)) ∧
    ¬ OrdinaryIdentifies Bond refPose Planar ∧
    (∀ E ∈ Planar, ¬ JointIdentifies Bond refPose (shape E)) ∧
    JointIdentifies Bond refPose Planar ∧
    ∀ g ∈ K, register cis trans g ⊆ Planar ×ˢ Planar ∧
      ∀ m, Marks Bond m → (common m (register cis trans g) ↔ Allowed m g) := by
  have same := indistinguishable (X := Planar) fun _ => either
  refine ⟨same,fun h => isotope_difference (h _ _ (ink_marks false) (ink_marks true) same),
    fun _ e => single_fails (either e),(joint_criterion planar_sub planar_closed).mpr
    ⟨⟨trans,trans_mem,trans_mask.2.1⟩,⟨cis,cis_mem,cis_mask.2.2⟩⟩,
    fun g k => ⟨?_,cis_trans_solve k⟩⟩
  rintro i (rfl|e)
  · exact ⟨cis_mem,planar_closed _ cis_mem g k⟩
  rw [mem_singleton_iff] at e
  rw [e]
  exact ⟨trans_mem,planar_closed _ trans_mem g k⟩

theorem isotope_test :
    common (ink false) (register cis trans B) ∧ ¬ common (ink true) (register cis trans B) := by
  have k := (candidates_iff B).mpr (.inr (.inr (.inl rfl)))
  rw [cis_trans_solve k _ (ink_marks false),cis_trans_solve k _ (ink_marks true),plain,coloured]
  exact ⟨.inr (.inr (.inl rfl)),by decide⟩

assert_kernel_only planar_sub
assert_kernel_only planar_closed
assert_kernel_only cis_mem
assert_kernel_only trans_mem
assert_kernel_only planar_two
assert_kernel_only either
assert_kernel_only single_fails
assert_kernel_only cis_trans_solve
assert_kernel_only sharp
assert_kernel_only isotope_test

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
