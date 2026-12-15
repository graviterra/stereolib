import TetraStereo.Combinatorics.UniversalOrbitTensorPentagon

/-!
# Even arbitrary overlapping rectangles require the continuum

One accepted point on the upper boundary per left input suffices.
Each sound rectangle can cover at most one of these points.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Cardinal
variable {lo hi : ℚ}

abbrev Interval := Icc (0:ℝ) (1/2)

theorem interval_card : #Interval = 𝔠 := mk_Icc_real (by norm_num : (0:ℝ) < 1/2)

def Covers (lo hi : ℚ) (neg : Bool) {T : Type} (A B : T → Set Scalar) : Prop :=
  ∀ x, left.Holds x → ∀ y, (∃ t, x ∈ A t ∧ y ∈ B t) ↔ y ∈ future (R lo hi neg) x

theorem Window.cover_lower (h : Window lo hi) (neg : Bool)
    {T : Type} (A B : T → Set Scalar) (cover : Covers lo hi neg A B) : 𝔠 ≤ #T := by
  have good (u : Interval) : left.Holds (atValue u.val) := (left_iff _).mpr u.property
  choose y hy hr hm using fun u : Interval => h.witness (good u)
  choose t ha hb using fun u : Interval => (cover _ (good u) _).mpr (hm u neg)
  have separate (i j : Interval) (lt : i.val < j.val) (eq : t i = t j) : False :=
    h.excludes (neg := neg) (z := atValue j.val) (good i) lt (hy i).2 (hr i)
      ((cover _ (good j) _).mp ⟨t i,eq.symm ▸ ha j,hb i⟩)
  have inj : Function.Injective t := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact (separate i j lt eq).elim
    · exact Subtype.ext e
    exact (separate j i gt eq.symm).elim
  rw [← interval_card]
  exact Cardinal.mk_le_of_injective inj

theorem cover_upper (lo hi : ℚ) (neg : Bool) :
    ∃ A B : Interval → Set Scalar, Covers lo hi neg A B := by
  refine ⟨fun t => {atValue t.val}, fun t => future (R lo hi neg) (atValue t.val),?_⟩
  intro x hx y
  constructor
  · rintro ⟨i,hi',hy⟩
    change x = atValue i.val at hi'
    exact hi'.symm ▸ hy
  intro hy
  let i : Interval := ⟨_,(left_iff _).mp hx⟩
  have e : x = atValue i.val := by funext j; cases j; rfl
  rw [e] at hy
  exact ⟨i,e,hy⟩

assert_kernel_only interval_card
assert_kernel_only Window.cover_lower
assert_kernel_only cover_upper
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
