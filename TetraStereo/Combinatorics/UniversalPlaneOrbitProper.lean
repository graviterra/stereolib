import TetraStereo.Combinatorics.UniversalPlaneOrbitProfile

/-!
# Exact count of labelled proper-motion classes

Choose a single injective realization as the reference. For any other
realization the disagreement of their signs is constant on each
nonflat profile. Conversely each assignment of these disagreements
gives an injective normalized realization. The two maps are inverse
up to proper motions, even at labels with zero height.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open HexagonStrip HexagonCage

noncomputable section
variable {I : Type} (F : Frame I)

/-- The equivalence relation is actual proper motion, without any
assumption on the input data. -/
def rigid : Setoid F.Realization where
  r p q := Proper p.val q.val
  iseqv := by
    refine ⟨fun p => ?_,fun {p q} h => ?_,fun {p q r} h g => ?_⟩
    · exact (sameShape_iff F.a _ _).mp ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
    · obtain ⟨d,v⟩ := (sameShape_iff F.a _ _).mpr h
      exact (sameShape_iff F.a _ _).mp ⟨fun i j => (d i j).symm,fun i j k => (v i j k).symm⟩
    obtain ⟨d,v⟩ := (sameShape_iff F.a _ _).mpr h
    obtain ⟨e,w⟩ := (sameShape_iff F.a _ _).mpr g
    exact (sameShape_iff F.a _ _).mp
      ⟨fun i j => (d i j).trans (e i j), fun i j k => (v i j k).trans (w i j k)⟩

abbrev Orbits := Quotient F.rigid

def orbit (p : F.Realization) : F.Orbits := Quotient.mk _ p

theorem orbit_eq (p q : F.Realization) :
    F.orbit p = F.orbit q ↔ Proper p.val q.val :=
  ⟨Quotient.exact,Quotient.sound (s := F.rigid) (a := p) (b := q)⟩

private theorem xor_eq (a b c d : Bool) (h : a = b ↔ c = d) :
    (a ^^ c) = (b ^^ d) := by decide +revert

private theorem xor_undo (a b : Bool) : (a ^^ (a ^^ b)) = b := by decide +revert

private theorem xor_cancel (a b c : Bool) (h : (a ^^ b) = (a ^^ c)) :
    b = c := by decide +revert

variable (hu : 0 < F.u) (hw : 0 < F.w) (r : F.Realization)

include hu hw in
theorem orbit_signs (p q : F.Realization) :
    F.orbit p = F.orbit q ↔ F.signs p.val = F.signs q.val := by
  rw [F.orbit_eq]
  refine ⟨F.signs_proper,fun e => ?_⟩
  have h := (F.normalize_proper hu hw p.property.1).2
  have g := (F.normalize_proper hu hw q.property.1).2
  rw [e] at h
  obtain ⟨d,v⟩ := (sameShape_iff F.a _ _).mpr h
  obtain ⟨d',v'⟩ := (sameShape_iff F.a _ _).mpr g
  exact (sameShape_iff F.a _ _).mp
    ⟨fun i j => (d i j).trans (d' i j).symm,fun i j k => (v i j k).trans (v' i j k).symm⟩

/-- Compute the relative sign on one representative of each profile. -/
def difference (p : F.Realization) (t : F.Profile) :=
  let i := t.property.choose.val
  F.signs r.val i ^^ F.signs p.val i

include hu hw in
theorem shift_difference (p : F.Realization) :
    F.shifted r (F.difference r p) = F.signs p.val := by
  funext i
  by_cases hi : 0 < F.h i
  · let t := F.slot i hi
    let j := t.property.choose.val
    have e : F.profile j = F.profile i := t.property.choose_spec
    have bit : F.difference r p t = (F.signs r.val i ^^ F.signs p.val i) :=
      xor_eq _ _ _ _ ((F.profile_sign hu hw r e).trans (F.profile_sign hu hw p e).symm)
    rw [shifted,dif_pos hi,bit,xor_undo]
  rw [shifted,dif_neg hi,F.sign_flat hu hw p i hi]

def place (g : F.Profile → Bool) : F.Orbits := F.orbit (F.shiftedPose hu hw r g)

theorem place_bijective : Function.Bijective (F.place hu hw r) := by
  constructor
  · intro g k eq
    rw [place,place,F.orbit_signs hu hw,F.shiftedPose_signs,F.shiftedPose_signs] at eq
    funext t
    obtain ⟨_,⟨i,hi⟩,rfl⟩ := t
    have at_i := congrFun eq i
    simp only [shifted,dif_pos hi] at at_i
    exact xor_cancel _ _ _ at_i
  intro o
  refine Quotient.inductionOn o fun p => ⟨F.difference r p,?_⟩
  change F.orbit _ = F.orbit p
  rw [F.orbit_signs hu hw,F.shiftedPose_signs,F.shift_difference hu hw]

def orbitEquiv : (F.Profile → Bool) ≃ F.Orbits :=
  Equiv.ofBijective _ (F.place_bijective hu hw r)

theorem profile_finite [Finite I] : Finite F.Profile := by
  apply Finite.of_surjective (fun i : {i // 0 < F.h i} => F.slot i.val i.property)
  rintro ⟨_,i,rfl⟩
  exact ⟨i,rfl⟩

include hu hw r in
theorem orbit_count [Finite I] : Nat.card F.Orbits = 2 ^ Nat.card F.Profile := by
  letI := F.profile_finite
  rw [← Nat.card_congr (F.orbitEquiv hu hw r),Nat.card_fun]
  simp

assert_kernel_only orbit_eq
assert_kernel_only orbit_signs
assert_kernel_only shift_difference
assert_kernel_only place_bijective
assert_kernel_only orbit_count
end
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
