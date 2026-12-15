import TetraStereo.Combinatorics.UniversalPlaneOrbitProper

/-!
# Exact count of completed distance tables from three rows

Each completed table with a nonflat point has exactly two proper-motion
classes, distinguished by that point's oriented volume. Reversing every
coordinate exchanges the two. A wholly planar configuration instead has
one proper-motion class and one completed table.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open HexagonStrip HexagonCage

noncomputable section
variable {I : Type} (F : Frame I)

abbrev Tables := ↥(Set.range fun p : F.Realization => Atlas.Height.table p.val)

def distances (r : F.Realization) : F.Tables := ⟨_,r,rfl⟩

def reversePose (r : F.Realization) : F.Realization :=
  ⟨-r.val,fun j hj i => (Atlas.neg_distance r.val i j).trans (r.property.1 j hj i),
    fun _ _ h => r.property.2 (neg_injective h)⟩

theorem reverse_distances (r : F.Realization) :
    F.distances (F.reversePose r) = F.distances r :=
  Subtype.ext (funext fun i => funext fun j => Atlas.neg_distance r.val i j)

def tableAndSide (i : I) : F.Orbits → F.Tables × Bool :=
  Quotient.lift (fun p : F.Realization => (F.distances p,F.signs p.val i)) (by
    intro p q m
    exact Prod.ext (Subtype.ext (funext fun a => funext fun b => proper_distances m a b))
      (congrFun (F.signs_proper m) i))

variable (hu : 0 < F.u) (hw : 0 < F.w) {i : I} (hi : 0 < F.h i)
include hu hw hi

theorem nonflat (r : F.Realization) : volumeAt F.a r.val F.b F.c i ≠ 0 := by
  have proper := (F.normalize_proper hu hw r.property.1).2
  rw [((sameShape_iff F.a _ _).mpr proper).2,F.pose_volume hu hw r]
  have hp : Real.sqrt (F.h i:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Rat.cast_pos.mpr hi)
  refine mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (Rat.cast_pos.mpr hu))
    (Real.sqrt_ne_zero'.mpr (Rat.cast_pos.mpr hw))) ?_
  split
  · exact hp
  exact neg_ne_zero.mpr hp

theorem reverse_side (r : F.Realization) :
    F.signs (F.reversePose r).val i ≠ F.signs r.val i := by
  change F.signs (-r.val) i ≠ _
  rw [signs,signs,Atlas.volume_neg]
  rcases lt_or_gt_of_ne (F.nonflat hu hw hi r) with neg | pos
  · simp [neg,not_lt.mpr neg.le]
  simp [pos,not_lt.mpr pos.le]

theorem tableAndSide_bijective : Function.Bijective (F.tableAndSide i) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun p q => ?_
    change (F.distances p,F.signs p.val i) = (F.distances q,F.signs q.val i) →
      F.orbit p = F.orbit q
    intro eq
    have tab := congrArg Subtype.val (Prod.mk.inj eq).1
    have all (a b : I) : ‖p.val a-p.val b‖^2 = ‖q.val a-q.val b‖^2 :=
      congrFun (congrFun tab a) b
    rcases Atlas.proper_or_neg all with same | opposite
    · exact (F.orbit_eq p q).mpr same
    exact (F.reverse_side hu hw hi q
      ((congrFun (F.signs_proper opposite) i).symm.trans (Prod.mk.inj eq).2)).elim
  rintro ⟨⟨_,p,rfl⟩,bit⟩
  by_cases e : F.signs p.val i = bit
  · exact ⟨F.orbit p,Prod.ext rfl e⟩
  have other : F.signs (F.reversePose p).val i = bit := by
    have diff := F.reverse_side hu hw hi p
    revert diff e
    generalize F.signs (F.reversePose p).val i = a
    generalize F.signs p.val i = b
    cases a <;> cases b <;> cases bit <;> decide
  exact ⟨F.orbit (F.reversePose p),Prod.ext (F.reverse_distances p) other⟩

omit hu hw hi in
def tableEquiv (hu : 0 < F.u) (hw : 0 < F.w) (hi : 0 < F.h i) :
    F.Orbits ≃ F.Tables × Bool :=
  Equiv.ofBijective _ (F.tableAndSide_bijective hu hw hi)

omit hi in
theorem table_count [Finite I] (r : F.Realization) :
    Nat.card F.Tables = 2 ^ (Nat.card F.Profile - 1) := by
  letI := F.profile_finite
  by_cases some : ∃ j, 0 < F.h j
  · obtain ⟨j,hj⟩ := some
    have pos : 0 < Nat.card F.Profile := Nat.card_pos_iff.mpr ⟨⟨F.slot j hj⟩,inferInstance⟩
    have count := Nat.card_congr (F.tableEquiv hu hw hj)
    rw [F.orbit_count hu hw r,Nat.card_prod] at count
    have two : Nat.card Bool = 2 := by simp
    rw [two] at count
    apply mul_right_cancel₀ (show (2:ℕ) ≠ 0 by decide)
    rw [← count,← pow_succ,Nat.sub_add_cancel pos]
  haveI : IsEmpty F.Profile := by
    constructor
    rintro ⟨_,⟨j,hj⟩,_⟩
    exact some ⟨j,hj⟩
  haveI : Subsingleton F.Tables := by
    constructor
    rintro ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
    have eq : F.signs p.val = F.signs q.val := by
      funext j
      have flat : ¬ 0 < F.h j := fun h => some ⟨j,h⟩
      rw [F.sign_flat hu hw p j flat,F.sign_flat hu hw q j flat]
    have m := (F.orbit_eq p q).mp ((F.orbit_signs hu hw p q).mpr eq)
    exact Subtype.ext (funext fun a => funext fun b => proper_distances m a b)
  rw [Nat.card_of_subsingleton (F.distances r),Nat.card_of_isEmpty]
  rfl

assert_kernel_only reverse_distances
assert_kernel_only nonflat
assert_kernel_only reverse_side
assert_kernel_only tableAndSide_bijective
assert_kernel_only table_count
end
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
