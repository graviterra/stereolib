import TetraStereo.Combinatorics.UniversalStereoForgetting

/-!
# Deciding which measurements can be discarded

Split the measurements into dispensable candidates Z and retained readings Y.
Keeping a feasibility mask for (Z,Y) and an answer table for (Y,answer) is
lossless exactly when every two compatible facts have a common realization.
Dropping Z even from the feasibility mask has a stronger, separate criterion.
-/

set_option autoImplicit false
namespace TetraStereo.Combinatorics.UniversalStereo.Forgetting

open Universal Universal.Choice.Orbit.Cut

variable {Z Y B I A : Type} {zs : List Z} {ys : List Y} {bs : List B}

theorem both_full (hz : ∀ i, i ∈ zs) (hy : ∀ j, j ∈ ys) : ∀ k, k ∈ names zs ys := by
  rintro (i | j) <;> simp [names, hz, hy]

section Mask
variable [DecidableEq Z] [DecidableEq Y]

/-- Eliminate Z separately for each answer, before any later query. -/
def drop (zs : List Z) (ys : List Y) (t : Table (Z ⊕ Y) B) : Table Y B :=
  fun a => projectLeft zs ys (t a)

/-- Recombine a joint feasibility mask and the smaller answer table. -/
def joinMask (mask : Formula (Z ⊕ Y)) (reduced : Table Y B) : Table (Z ⊕ Y) B :=
  fun a => mask.and ((reduced a).rename Sum.inr)

def domain (bs : List B) (t : Table (Z ⊕ Y) B) := Formula.any bs t

def safe (zs : List Z) (ys : List Y) (bs : List B) (t : Table (Z ⊕ Y) B) : Bool :=
  same (names zs ys) bs t (joinMask (domain bs t) (drop zs ys t))

def erase (zs : List Z) (ys : List Y) (bs : List B) (t : Table (Z ⊕ Y) B) : Bool :=
  same (names zs ys) bs t (joinMask .top (drop zs ys t))

variable (hz : ∀ i, i ∈ zs) (hy : ∀ j, j ∈ ys) (hb : ∀ b, b ∈ bs)
include hz hy hb

/-- The exact criterion with a proposed domain mask, possibly the constant true mask. -/
theorem masked_iff (t : Table (Z ⊕ Y) B) (mask : Formula (Z ⊕ Y)) :
    same (names zs ys) bs t (joinMask mask (drop zs ys t)) = true ↔
      ∀ a z y, (t a).Holds (Sum.elim z y) ↔
        mask.Holds (Sum.elim z y) ∧ ∃ w, (t a).Holds (Sum.elim w y) := by
  rw [same_iff (both_full hz hy) hb]
  have key (a : B) (z : Z → ℝ) (y : Y → ℝ) :
      (joinMask mask (drop zs ys t) a).Holds (Sum.elim z y) ↔
        mask.Holds (Sum.elim z y) ∧ ∃ w, (t a).Holds (Sum.elim w y) := by
    rw [joinMask, Formula.Holds, Formula.holds_rename, drop, projectLeft_iff _ hz hy]
    rfl
  constructor
  · exact fun h a z y => (h a _).trans (key a z y)
  intro h a u
  have e : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by funext i; cases i <;> rfl
  rw [e, key, h]

/-- Each feasible reading must admit every answer obtainable at the same
retained values. No choice or uniqueness of an underlying placement is needed. -/
theorem safe_iff (t : Table (Z ⊕ Y) B) :
    safe zs ys bs t = true ↔
      ∀ a z y, (∃ b, (t b).Holds (Sum.elim z y)) →
        (∃ w, (t a).Holds (Sum.elim w y)) → (t a).Holds (Sum.elim z y) := by
  rw [safe, masked_iff hz hy hb]
  simp only [domain, Formula.holds_any, hb, true_and]
  constructor
  · exact fun h a z y u v => (h a z y).mpr ⟨u, v⟩
  exact fun h a z y => ⟨fun u => ⟨⟨a, u⟩, ⟨z, u⟩⟩, fun u => h a z y u.1 u.2⟩

/-- Failure is exactly a missing combination, witnessed by two possibilities
and the impossibility of combining their asserted parts. -/
theorem unsafe_iff (t : Table (Z ⊕ Y) B) :
    safe zs ys bs t = false ↔
      ∃ a z y b w, (t b).Holds (Sum.elim z y) ∧ (t a).Holds (Sum.elim w y) ∧
        ¬ (t a).Holds (Sum.elim z y) := by
  rw [← Bool.not_eq_true, safe_iff hz hy hb]
  push Not
  constructor
  · rintro ⟨a,z,y,⟨b,h⟩,⟨w,k⟩,n⟩
    exact ⟨a,z,y,b,w,h,k,n⟩
  rintro ⟨a,z,y,b,w,h,k,n⟩
  exact ⟨a,z,y,⟨b,h⟩,⟨w,k⟩,n⟩

/-- Erasing all dependence on Z, even for rejection, requires uniformity at
*every* Z. An infeasible value is allowed to distinguish two inputs. -/
theorem erase_iff (t : Table (Z ⊕ Y) B) :
    erase zs ys bs t = true ↔
      ∀ a z w y, (t a).Holds (Sum.elim z y) ↔ (t a).Holds (Sum.elim w y) := by
  rw [erase, masked_iff hz hy hb]
  simp only [Formula.Holds, true_and]
  constructor
  · intro h a z w y
    exact (h a z y).trans (h a w y).symm
  intro h a z y
  exact ⟨fun u => ⟨z,u⟩, fun ⟨w,u⟩ => (h a w z y).mp u⟩

end Mask

section Chemical
variable [DecidableEq Z] [DecidableEq Y] [DecidableEq I]
variable {atoms : List I} {as : List A}
variable (hi : ∀ i, i ∈ atoms) (hz : ∀ i, i ∈ zs) (hy : ∀ j, j ∈ ys) (ha : ∀ a, a ∈ as)
include hi hz hy ha

/-- Raw geometric statement. Independent witnesses for the two facts may
be replaced by a third placement satisfying both exactly when the check passes. -/
theorem common_iff (m : Request I (Z ⊕ Y) A) :
    safe zs ys (menu as) (table atoms (names zs ys) as m) = true ↔
      ∀ a z y, (∃ p, Realizes m.base p ∧ m.measure.Holds (Sum.elim (encode p) (Sum.elim z y))) →
        (∃ w, Attainable m a (Sum.elim w y)) → Attainable m a (Sum.elim z y) := by
  rw [safe_iff hz hy (menu_full ha)]
  simp only [table_iff hi (both_full hz hy) ha, feasible_iff]

theorem forget_iff (m : Request I (Z ⊕ Y) A) :
    erase zs ys (menu as) (table atoms (names zs ys) as m) = true ↔
      ∀ a z w y, Attainable m a (Sum.elim z y) ↔ Attainable m a (Sum.elim w y) := by
  rw [erase_iff hz hy (menu_full ha)]
  simp only [table_iff hi (both_full hz hy) ha]

end Chemical

assert_kernel_only both_full
assert_kernel_only masked_iff
assert_kernel_only safe_iff
assert_kernel_only unsafe_iff
assert_kernel_only erase_iff
assert_kernel_only common_iff
assert_kernel_only forget_iff

end TetraStereo.Combinatorics.UniversalStereo.Forgetting
