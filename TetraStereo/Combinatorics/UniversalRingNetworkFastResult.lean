import TetraStereo.Combinatorics.UniversalRingNetworkFastSpectrum

/-!
# The exact ambiguity of the six-site example

For the plain marking every candidate copy gives a positive ordinary
comparison. There are exactly two compatible groups, the simultaneous
flip and identity subgroup, and the full group of order four. A common
correspondence eliminates this ambiguity in every positive radius.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Fork
open Equiv Set Recover Flex Universal.Choice.Orbit

variable {X : Set (Table Site)} {m : Marking Site}

private theorem boundary_group (w : Window Bond base X) (rep : Represents forkMasks X)
    (hm : Marks Bond m) (same : concordant X (orbit (ink false)) (orbit m)) :
    stabilizer m (table base) = stabilizer (ink true) (table base) ∨
    stabilizer m (table base) = stabilizer (ink false) (table base) := by
  let H := stabilizer m (table base)
  have fit := (ordinary_iff w (ink_marks false) hm (orbit_faithful _) (orbit_faithful _)).mp same
  have predict (a b : Perm Site) (ca : a ∈ candidates Bond base)
      (s : ({1,b} : Finset (Perm Site)) ∈ forkMasks) : a ∈ H ∨ b⁻¹ * a ∈ H := by
    have plainHit : hit (stabilizer (ink false) (table base)) ↑({1,b} : Finset (Perm Site)) a :=
      ⟨a,(plain a).mpr ((all_candidates a).mp ca),by simp⟩
    obtain ⟨g,hg,v⟩ := (fit _ ((rep _).mp s) a ca).mp plainHit
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at v
    rcases v with e|e
    · left
      rw [mul_inv_eq_one.mp e]
      exact hg
    right
    rw [← e,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
    exact hg
  have x := predict A B ((all_candidates _).mpr (.inr (.inl rfl))) (by simp [forkMasks])
  have y := predict B A ((all_candidates _).mpr (.inr (.inr (.inl rfl)))) (by simp [forkMasks])
  rw [show B⁻¹ * A = AB by ext i; cases i <;> rfl] at x
  rw [show A⁻¹ * B = AB by ext i; cases i <;> rfl] at y
  have z : AB ∈ H := x.elim (fun a => y.elim (fun b => H.mul_mem a b) id) id
  by_cases a : A ∈ H
  · have b := H.mul_mem a z
    rw [show A * AB = B by ext i; cases i <;> rfl] at b
    right
    ext g
    rw [plain]
    exact ⟨fun h => four h.2,fun h => by
      rcases h with rfl|rfl|rfl|rfl
      · exact H.one_mem
      · exact a
      · exact b
      exact z⟩
  have b : B ∉ H := by
    intro u
    have prod := H.mul_mem u z
    rw [show B * AB = A by ext i; cases i <;> rfl] at prod
    exact a prod
  left
  ext g
  rw [coloured]
  constructor
  · intro h
    rcases four h.2 with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact (a h).elim
    · exact (b h).elim
    exact .inr rfl
  rintro (rfl|rfl)
  · exact H.one_mem
  exact z

/-- Exact central groups compatible with all merges of the plain
marking. Neither the separate flips nor the identity alone suffice. -/
theorem compatible_iff (w : Window Bond base X) (rep : Represents forkMasks X)
    (H : Finset (Perm Site)) :
    (∃ m, Marks Bond m ∧ (↑H : Set (Perm Site)) = stabilizer m (table base) ∧
      concordant X (orbit (ink false)) (orbit m)) ↔
    H ∈ ({{1,AB},{1,A,B,AB}} : Finset (Finset (Perm Site))) := by
  have h1 : (↑({1,AB} : Finset (Perm Site)) : Set (Perm Site)) =
      stabilizer (ink true) (table base) := by
    ext g
    simp [coloured]
  have h2 : (↑({1,A,B,AB} : Finset (Perm Site)) : Set (Perm Site)) =
      stabilizer (ink false) (table base) := by
    ext g
    simp [plain]
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨m,hm,eq,same⟩
    rcases boundary_group w rep hm same with hi|hi
    · exact .inl (Finset.coe_injective (eq.trans ((congrArg SetLike.coe hi).trans h1.symm)))
    exact .inr (Finset.coe_injective (eq.trans ((congrArg SetLike.coe hi).trans h2.symm)))
  rintro (rfl|rfl)
  · exact ⟨_,ink_marks true,h1,indistinguishable w.real⟩
  exact ⟨_,ink_marks false,h2,fun _ _ _ _ => Iff.rfl⟩

theorem two_survivors : fastDecode atomList Bond inputD forkMasks (fun _ _ => true) =
    {{1,AB},{1,A,B,AB}} := by
  have w := full_window Bond base_injective
  rw [fastDecode_eq atomList Bond inputD atomList_full inputD_eq]
  ext H
  rw [← compatible_iff w full_masks]
  apply decode_iff atomList Bond inputD atomList_full inputD_eq w full_masks
    (ink_marks false) (orbit_faithful _)
  intro S s
  obtain ⟨E,e,eq⟩ := (full_masks S).mp s
  refine ⟨E,e,eq,fun g hg => iff_of_true rfl ?_⟩
  exact (orbit_faithful _ _ _).mpr ⟨g,((plain g).mpr ((all_candidates g).mp hg)).1,rfl⟩

theorem joint_passes : jointCheck atomList Bond inputD forkMasks = true := by
  have w := full_window Bond base_injective
  rw [jointCheck_iff atomList Bond inputD atomList_full inputD_eq w full_masks,
    joint_criterion w]
  intro g _ ne
  by_cases e : g = A
  · subst g
    refine ⟨_,(full_masks {1,B}).mp (by simp [forkMasks]),?_⟩
    simp [ne,show A ≠ B by decide]
  exact ⟨_,(full_masks {1,A}).mp (by simp [forkMasks]),by simp [ne,e]⟩

theorem ordinary_rejects : fastOrdinaryCheck atomList Bond inputD forkMasks = false := by
  have w := full_window Bond base_injective
  rw [fastOrdinaryCheck_eq atomList Bond inputD atomList_full inputD_eq,← Bool.not_eq_true,
    ordinaryCheck_iff atomList Bond inputD atomList_full inputD_eq w full_masks]
  exact ordinary_fails w.real

theorem all_radii {r : ℝ} (pos : 0 < r) :
    JointIdentifies Bond base (ball Bond base r) ∧
    ¬ OrdinaryIdentifies Bond base (ball Bond base r) ∧
    ∀ H : Finset (Perm Site),
      (∃ m, Marks Bond m ∧ (↑H : Set (Perm Site)) = stabilizer m (table base) ∧
        concordant (ball Bond base r) (orbit (ink false)) (orbit m)) ↔
      H ∈ ({{1,AB},{1,A,B,AB}} : Finset (Finset (Perm Site))) := by
  have w := local_window Bond base_injective pos
  have rep := three_masks (Metric.ball_mem_nhds _ pos)
  exact ⟨(jointCheck_iff atomList Bond inputD atomList_full inputD_eq w rep).mp joint_passes,
    ordinary_fails w.real,compatible_iff w rep⟩

assert_kernel_only compatible_iff
assert_kernel_only two_survivors
assert_kernel_only joint_passes
assert_kernel_only ordinary_rejects
assert_kernel_only all_radii

end TetraStereo.Combinatorics.RingBoundary.Network.Fork
