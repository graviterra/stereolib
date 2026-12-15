import TetraStereo.Combinatorics.UniversalOrbitCatalogue
import TetraStereo.Combinatorics.UniversalOrbitGeometryMirror

/-!
# Counting the two-handed part even inside a flexible domain

Subtracting the two orbit counts is inadequate for two infinite sets.
Instead, restrict the real formula first to those chiral placements with
a realized partner, then count its reflection-forgetting classes. This
also works when the original constraints select only one hand on parts
of the domain.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit
open Cell
variable {α β : Type}

open UniversalStereo Cardinal Set Mirror

variable {I : Type} [DecidableEq I] (atoms : List I) (m : Marking I) (f : Formula (XYZ I))

def pairedF :=
  let g := mirrorF atoms m
  f.and ((selfF g).not.and (availableF (coordinates atoms) g f))

def countPairs := count m true atoms (pairedF atoms m f)

def countOutcome (s : Outcome) := count m false atoms (query atoms m f s)

variable {atoms} (full : ∀ i, i ∈ atoms)
include full

theorem pairedF_iff (x : XYZ I → ℝ) :
    (pairedF atoms m f).Holds x ↔ f.Holds x ∧ Chiral m x ∧ available m (domain f) x := by
  simp only [pairedF,Formula.Holds,selfF_iff,mirrorF_iff full,availableF_iff _ _ full,Chiral,ne_eq]

theorem paired_image : orbit m true '' domain (pairedF atoms m f) = pairs m (domain f) := by
  ext q
  rw [pairs_iff]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨hx,hc,y,e,hy⟩ := (pairedF_iff m f full x).mp h
    exact ⟨x,hx,rfl,hc,y,hy,e⟩
  rintro ⟨x,hx,rfl,hc,y,hy,e⟩
  exact ⟨x,(pairedF_iff m f full x).mpr ⟨hx,hc,y,e,hy⟩,rfl⟩

variable [Fintype I]

theorem countPairs_spec :
    #(pairs m (domain f)) = match countPairs atoms m f with
      | some n => (n : Cardinal)
      | none => 𝔠 := by
  rw [← paired_image m f full]
  exact count_spec m true full _

theorem countOutcome_spec (s : Outcome) :
    #(orbit m false '' {x | x ∈ domain f ∧ Is m (domain f) x s}) =
      match countOutcome atoms m f s with
      | some n => (n : Cardinal)
      | none => 𝔠 := by
  have e : {x | x ∈ domain f ∧ Is m (domain f) x s} = domain (query atoms m f s) :=
    Set.ext fun x => (query_iff m f s full x).symm
  rw [e]
  exact count_spec m false full _

assert_kernel_only pairedF_iff
assert_kernel_only paired_image
assert_kernel_only countPairs_spec
assert_kernel_only countOutcome_spec
end TetraStereo.Combinatorics.Universal.Choice.Orbit
