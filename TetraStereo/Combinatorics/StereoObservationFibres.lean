import Mathlib.Algebra.Group.Subgroup.Map
import TetraStereo.KernelOnly

/-! # Supports of records of additive observations

The index type lists just the observations fixed by the record. For a binary
linear model the realization group is its space of admissible configurations,
the observation maps are the selected coordinate forms with values in ℤ/2,
and the report homomorphism can retain a different set of coordinates.
Neither finiteness nor injectivity of the report is needed.
-/

namespace TetraStereo.Combinatorics.StereoObservationFibres

variable {I J X A B Y : Type*} [AddCommGroup X] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup Y]

/-- Realizations satisfying every measured value in a record. -/
def fibre (f : I → X →+ A) (value : I → A) : Set X :=
  {x | ∀ i, f i x = value i}

/-- Changes of realization invisible to every selected observation. -/
def commonKernel (f : I → X →+ A) : AddSubgroup X where
  carrier := {x | ∀ i, f i x = 0}
  zero_mem' := fun i => map_zero (f i)
  add_mem' := fun {x y} hx hy i => by rw [map_add, hx i, hy i, add_zero]
  neg_mem' := fun {x} hx i => by rw [map_neg, hx i, neg_zero]

/-- The additive coset through a chosen representative. -/
def coset (a : X) (K : AddSubgroup X) : Set X := {x | x - a ∈ K}

/-- Every compatible record has a fibre obtained by translating its common
zero kernel by any one realization of the record. -/
theorem fibre_eq_coset (f : I → X →+ A) (value : I → A) {a : X}
    (ha : a ∈ fibre f value) : fibre f value = coset a (commonKernel f) := by
  ext x
  change (∀ i, f i x = value i) ↔ ∀ i, f i (x - a) = 0
  constructor
  · intro hx i
    exact (map_sub (f i) x a).trans (sub_eq_zero.mpr ((hx i).trans (ha i).symm))
  · intro hx i
    have hi := hx i
    rw [map_sub, sub_eq_zero] at hi
    exact hi.trans (ha i)

/-- All differences between elements of a nonempty coset recover exactly
the subgroup of translations, independently of the chosen representative. -/
theorem differences_coset (a : X) (K : AddSubgroup X) :
    {d | ∃ x ∈ coset a K, ∃ y ∈ coset a K, x - y = d} = (K : Set X) := by
  ext d
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have h := K.sub_mem hx hy
    change (x - a) - (y - a) ∈ K at h
    simpa only [sub_sub_sub_cancel_right] using h
  · intro hd
    exact ⟨d + a, by simpa [coset] using hd, a, by simp [coset], add_sub_cancel_right ..⟩

/-- Equality of cosets with potentially different kernels and base points. -/
theorem coset_eq_iff (a b : X) (K L : AddSubgroup X) :
    coset a K = coset b L ↔ K = L ∧ a - b ∈ K := by
  constructor
  · intro h
    have hKL : K = L := by
      apply SetLike.coe_injective
      rw [← differences_coset a K, h, differences_coset b L]
    refine ⟨hKL, ?_⟩
    have ha : a ∈ coset a K := by simp [coset]
    rw [h] at ha
    simpa [hKL, coset] using ha
  · rintro ⟨rfl, hab⟩
    ext x
    change x - a ∈ K ↔ x - b ∈ K
    constructor
    · intro hx
      simpa only [sub_add_sub_cancel] using K.add_mem hx hab
    · intro hx
      simpa only [sub_sub_sub_cancel_right] using K.sub_mem hx hab

/-- A reported support is the image of the latent fibre. Its direction is
the image of the invisible changes under the report, even if that report
merges distinct realizations. -/
theorem reported_support_eq_coset (report : X →+ Y) (f : I → X →+ A)
    (value : I → A) {a : X} (ha : a ∈ fibre f value) :
    report '' fibre f value = coset (report a) ((commonKernel f).map report) := by
  rw [fibre_eq_coset f value ha]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x - a, hx, map_sub report x a⟩
  · rintro ⟨d, hd, he⟩
    exact ⟨d + a, by simpa [coset] using hd, by rw [map_add, he, sub_add_cancel]⟩

/-- The exact inter-record test on the realization space. The records may
select different measurements and even use different value types. -/
theorem fibre_eq_iff (f : I → X →+ A) (g : J → X →+ B)
    (v : I → A) (w : J → B) {a b : X} (ha : a ∈ fibre f v) (hb : b ∈ fibre g w) :
    fibre f v = fibre g w ↔ commonKernel f = commonKernel g ∧ a - b ∈ commonKernel f := by
  rw [fibre_eq_coset f v ha, fibre_eq_coset g w hb, coset_eq_iff]

/-- Two compatible records give the same reported possibilities exactly
when their reported invisible changes agree and the reported representatives
differ by one of those changes. -/
theorem reported_support_eq_iff (report : X →+ Y) (f : I → X →+ A) (g : J → X →+ B)
    (v : I → A) (w : J → B) {a b : X} (ha : a ∈ fibre f v) (hb : b ∈ fibre g w) :
    report '' fibre f v = report '' fibre g w ↔
      (commonKernel f).map report = (commonKernel g).map report ∧
        report a - report b ∈ (commonKernel f).map report := by
  rw [reported_support_eq_coset report f v ha, reported_support_eq_coset report g w hb, coset_eq_iff]

assert_kernel_only TetraStereo.Combinatorics.StereoObservationFibres.fibre_eq_coset
assert_kernel_only TetraStereo.Combinatorics.StereoObservationFibres.differences_coset
assert_kernel_only TetraStereo.Combinatorics.StereoObservationFibres.coset_eq_iff
assert_kernel_only TetraStereo.Combinatorics.StereoObservationFibres.reported_support_eq_coset
assert_kernel_only TetraStereo.Combinatorics.StereoObservationFibres.fibre_eq_iff
assert_kernel_only TetraStereo.Combinatorics.StereoObservationFibres.reported_support_eq_iff

end TetraStereo.Combinatorics.StereoObservationFibres
