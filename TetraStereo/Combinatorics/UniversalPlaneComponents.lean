import TetraStereo.Combinatorics.UniversalPlaneOrbit

/-!
# Which changes preserve the extra readings?

Fix any realization of three noncollinear rows. Each additional distance
between two nonflat sites ties the *changes* in their profile signs.
Quotienting by these ties gives the components for an arbitrary directed
set of observations. No generic position or graph connectivity is needed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open HexagonStrip
noncomputable section
variable {I : Type} (F : Frame I) (E : I → I → Prop)

def tie (x y : F.Profile) :=
  ∃ (i j : I) (hi : 0 < F.h i) (hj : 0 < F.h j),
    E i j ∧ F.slot i hi = x ∧ F.slot j hj = y

abbrev Part := Quot (F.tie E)

def part (i : I) (hi : 0 < F.h i) : F.Part E := Quot.mk _ (F.slot i hi)

theorem part_surj (t : F.Part E) : ∃ (i : I) (hi : 0 < F.h i), F.part E i hi = t := by
  refine Quot.inductionOn t ?_
  rintro ⟨_,⟨i,hi⟩,rfl⟩
  exact ⟨i,hi,rfl⟩

theorem part_finite [Finite I] : Finite (F.Part E) := by
  letI := F.profile_finite
  exact Finite.of_surjective (Quot.mk (F.tie E)) (fun t => Quot.inductionOn t (fun x => ⟨x,rfl⟩))

def sheet (o : F.Orbits) : F.Tables :=
  Quotient.lift (fun p => F.distances p) (fun _ _ m =>
    Subtype.ext (funext fun a => funext fun b => proper_distances m a b)) o

variable (hu : 0 < F.u) (hw : 0 < F.w) (r : F.Realization)

def Matches (T : F.Tables) := ∀ i j, E i j → T.val i j = ‖r.val i-r.val j‖^2

abbrev Remaining := {o : F.Orbits // F.Matches E r (F.sheet o)}
abbrev Completions := {T : F.Tables // F.Matches E r T}

private theorem xor_parity (a b c d : Bool) :
    ((a ^^ c) = (b ^^ d) ↔ a = b) ↔ c = d := by decide +revert

private theorem sign_test {x t : ℝ} (pos : 0 < t) (a b c d : Bool) :
    x + (if (a ^^ c) = (b ^^ d) then -2 else 2) * t =
      x + (if a = b then -2 else 2) * t ↔ c = d := by
  refine Iff.trans ?_ (xor_parity a b c d)
  split <;> split <;> simp_all <;> linarith

theorem changed_pair (g : F.Profile → Bool) (i j : I) :
    (F.distances (F.shiftedPose hu hw r g)).val i j = ‖r.val i-r.val j‖^2 ↔
      ∀ (hi : 0 < F.h i) (hj : 0 < F.h j), g (F.slot i hi) = g (F.slot j hj) := by
  change ‖F.pose _ i - F.pose _ j‖^2 = _ ↔ _
  rw [proper_distances (F.normalize_proper hu hw r.property.1).2 i j,
    pair_dist, pair_dist]
  by_cases hi : 0 < F.h i
  · by_cases hj : 0 < F.h j
    · have hrad : 0 < F.pairRad i j :=
        mul_pos (lt_of_lt_of_le hi (le_max_left _ _)) (lt_of_lt_of_le hj (le_max_left _ _))
      have pos : 0 < Real.sqrt (F.pairRad i j) := Real.sqrt_pos.mpr (by exact_mod_cast hrad)
      simp only [shifted,dif_pos hi,dif_pos hj,sign_test pos]
      exact ⟨fun eq _ _ => eq,fun e => e hi hj⟩
    simp [pairRad,max_eq_right (le_of_not_gt hj),hj]
  simp [pairRad,max_eq_right (le_of_not_gt hi),hi]

def ConstOn (g : F.Profile → Bool) := ∀ ⦃x y⦄, F.tie E x y → g x = g y

theorem keeps_iff (g : F.Profile → Bool) :
    F.ConstOn E g ↔ F.Matches E r (F.sheet (F.orbitEquiv hu hw r g)) := by
  change _ ↔ ∀ i j, E i j → (F.distances (F.shiftedPose hu hw r g)).val i j = _
  simp only [changed_pair]
  constructor
  · exact fun h i j e hi hj => h ⟨i,j,hi,hj,e,rfl,rfl⟩
  rintro h _ _ ⟨i,j,hi,hj,e,rfl,rfl⟩
  exact h i j e hi hj

def componentBits : {g : F.Profile → Bool // F.ConstOn E g} ≃ (F.Part E → Bool) where
  toFun g := Quot.lift g.val (fun _ _ h => g.property h)
  invFun f := ⟨fun x => f (Quot.mk _ x),fun _ _ h => congrArg f (Quot.sound h)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun a => Quot.inductionOn a (fun _ => rfl)

def remainingEquiv : (F.Part E → Bool) ≃ F.Remaining E r :=
  (F.componentBits E).symm.trans ((F.orbitEquiv hu hw r).subtypeEquiv (F.keeps_iff E hu hw r))

include hu hw in
theorem remaining_count [Finite I] :
    Nat.card (F.Remaining E r) = 2 ^ Nat.card (F.Part E) := by
  letI := F.part_finite E
  rw [← Nat.card_congr (F.remainingEquiv E hu hw r),Nat.card_fun]
  simp

assert_kernel_only changed_pair
assert_kernel_only keeps_iff
assert_kernel_only remainingEquiv
assert_kernel_only remaining_count
end
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
