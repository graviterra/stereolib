import TetraStereo.Combinatorics.UniversalPlaneComponents

/-!
# Exact table count and the readings already forced

An off-plane pair has fixed distance exactly when its profiles lie in
the same component. A pair touching the plane is always fixed. Hence
an arbitrary additional measurement network works with no assumptions
on its cycle basis or the positions of coplanar sites.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open HexagonStrip
noncomputable section
variable {I : Type} (F : Frame I) (E : I → I → Prop)
  (hu : 0 < F.u) (hw : 0 < F.w) (r : F.Realization)

def fittedTable (o : F.Remaining E r) : F.Completions E r := ⟨F.sheet o.val,o.property⟩

theorem fitted_surj : Function.Surjective (F.fittedTable E r) := by
  rintro ⟨⟨_,p,rfl⟩,h⟩
  exact ⟨⟨F.orbit p,h⟩,rfl⟩

def restored (b : F.Part E → Bool) :=
  F.fittedTable E r (F.remainingEquiv E hu hw r b)

theorem restored_surj : Function.Surjective (F.restored E hu hw r) :=
  (F.fitted_surj E r).comp (F.remainingEquiv E hu hw r).surjective

theorem restored_pair (b : F.Part E → Bool) (i j : I) :
    (F.restored E hu hw r b).val.val i j = ‖r.val i-r.val j‖^2 ↔
      ∀ (hi : 0 < F.h i) (hj : 0 < F.h j), b (F.part E i hi) = b (F.part E j hj) :=
  F.changed_pair hu hw r (fun v => b (Quot.mk _ v)) i j

def Forced (i j : I) :=
  ∀ T : F.Completions E r, T.val.val i j = ‖r.val i-r.val j‖^2

include hu hw in
theorem forced_iff (i j : I) :
    F.Forced E r i j ↔
      ∀ (hi : 0 < F.h i) (hj : 0 < F.h j), F.part E i hi = F.part E j hj := by
  classical
  constructor
  · intro force hi hj
    let b := fun v => decide (F.part E i hi = v)
    have eq := (F.restored_pair E hu hw r b i j).mp (force _) hi hj
    simpa [b] using eq
  intro same T
  obtain ⟨b,rfl⟩ := F.restored_surj E hu hw r T
  exact (F.restored_pair E hu hw r b i j).mpr fun hi hj => congrArg b (same hi hj)

def splitBit {i : I} (hi : 0 < F.h i) :
    F.Remaining E r ≃ F.Completions E r × Bool :=
  let e : F.Remaining E r ≃ {t : F.Tables × Bool // F.Matches E r t.1} :=
    (F.tableEquiv hu hw hi).subtypeEquiv (by
      intro o
      refine Quotient.inductionOn o ?_
      exact fun _ => Iff.rfl)
  e.trans {
    toFun x := (⟨x.val.1,x.property⟩,x.val.2)
    invFun x := ⟨(x.1.val,x.2),x.1.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

def baseTable : F.Completions E r := ⟨F.distances r,fun _ _ _ => rfl⟩

include hu hw in
theorem completion_count [Finite I] :
    Nat.card (F.Completions E r) = 2 ^ (Nat.card (F.Part E) - 1) := by
  letI := F.part_finite E
  by_cases some : ∃ j, 0 < F.h j
  · obtain ⟨j,hj⟩ := some
    have pos : 0 < Nat.card (F.Part E) := Nat.card_pos_iff.mpr ⟨⟨F.part E j hj⟩,inferInstance⟩
    have count := Nat.card_congr (F.splitBit E hu hw r hj)
    rw [F.remaining_count E hu hw r,Nat.card_prod,show Nat.card Bool = 2 by simp] at count
    apply mul_right_cancel₀ (show (2:ℕ) ≠ 0 by decide)
    rw [← count,← pow_succ,Nat.sub_add_cancel pos]
  haveI : IsEmpty (F.Part E) := by
    constructor
    intro t
    obtain ⟨j,hj,_⟩ := F.part_surj E t
    exact some ⟨j,hj⟩
  haveI : Subsingleton (F.Completions E r) := by
    constructor
    intro T U
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    have force := (F.forced_iff E hu hw r i j).mpr (fun hi => (some ⟨i,hi⟩).elim)
    exact (force T).trans (force U).symm
  rw [Nat.card_of_subsingleton (F.baseTable E r),Nat.card_of_isEmpty]
  rfl

assert_kernel_only restored_surj
assert_kernel_only restored_pair
assert_kernel_only forced_iff
assert_kernel_only splitBit
assert_kernel_only completion_count
end
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
