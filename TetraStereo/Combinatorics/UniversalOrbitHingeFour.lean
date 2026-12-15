import TetraStereo.Combinatorics.UniversalOrbitHingeMinimum
import TetraStereo.Combinatorics.UniversalOrbitHingePose

/-!
# The achiral locus for a four-cycle with opposite sites interchangeable

Mark vertices 0 and 2 alike, leaving 1 and 3 distinct. The full
achiral locus is the union of the planar locus and the simultaneous
vanishing of two squared edge-length differences. In particular
every equilateral realization is achiral under these exchanges,
even when its four points span space.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}


def mark : Marking (Fin 4) where
  kind := ![0,1,0,2]
  bond i j := if i+1=j ∨ j+1=i then 1 else 0

def swap : Equiv.Perm (Fin 4) := Equiv.swap 0 2

@[simp] theorem swap_zero : swap 0 = 2 := rfl
@[simp] theorem swap_one : swap 1 = 1 := rfl
@[simp] theorem swap_two : swap 2 = 0 := rfl
@[simp] theorem swap_three : swap 3 = 3 := rfl

theorem swap_allowed : Allowed mark swap := by
  unfold Allowed
  decide

theorem allowed {π : Equiv.Perm (Fin 4)} (h : Allowed mark π) :
    π = Equiv.refl _ ∨ π = swap := by
  have one : π 1 = 1 :=
    (by decide : ∀ i, mark.kind i = mark.kind 1 → i = 1) _ (h.1 1)
  have three : π 3 = 3 :=
    (by decide : ∀ i, mark.kind i = mark.kind 3 → i = 3) _ (h.1 3)
  have pair : ∀ i, mark.kind i = 0 → i = 0 ∨ i = 2 := by decide
  have ne := π.injective.ne (by decide : (0 : Fin 4) ≠ 2)
  rcases pair _ (h.1 0) with u|u <;> rcases pair _ (h.1 2) with v|v
  · exact (ne (u.trans v.symm)).elim
  · left
    exact Equiv.ext fun i => by fin_cases i <;> first | exact one | exact three | exact u | exact v
  · right
    exact Equiv.ext fun i => by fin_cases i <;> first | exact one | exact three | exact u | exact v
  exact (ne (u.trans v.symm)).elim

def Balanced (p : Fin 4 → V) : Prop :=
  ‖p 0-p 1‖^2 = ‖p 2-p 1‖^2 ∧ ‖p 0-p 3‖^2 = ‖p 2-p 3‖^2

theorem balanced_distances (e : Balanced p) (i j : Fin 4) :
    ‖p i - p j‖^2 = ‖(p ∘ swap) i - (p ∘ swap) j‖^2 := by
  have f : ‖p 1 - p 0‖^2 = ‖p 1 - p 2‖^2 := by
    rw [norm_sub_rev (p 1) (p 0),norm_sub_rev (p 1) (p 2),e.1]
  have g : ‖p 3 - p 0‖^2 = ‖p 3 - p 2‖^2 := by
    rw [norm_sub_rev (p 3) (p 0),norm_sub_rev (p 3) (p 2),e.2]
  fin_cases i <;> fin_cases j <;> simp [e.1,e.2,f,g,norm_sub_rev (p 2) (p 0)]

theorem volume_swap (p : Fin 4 → V) :
    volumeAt 1 (p ∘ swap) 0 2 3 = -volumeAt 1 p 0 2 3 := by
  simp [volumeAt,det]
  ring

theorem achiral_iff :
    ¬ Mirror.Chiral mark (encode p) ↔ volumeAt 1 p 0 2 3 = 0 ∨ Balanced p := by
  rw [Mirror.Chiral,ne_eq,not_not,orbit_proper_iff]
  change (∃ π, Allowed mark π ∧ Proper p ((-p) ∘ π)) ↔ _
  constructor
  · rintro ⟨π,h,m⟩
    rcases allowed h with rfl|rfl
    · left
      have v : volumeAt 1 p 0 2 3 = volumeAt 1 (-p) 0 2 3 :=
        ((sameShape_iff 1 _ _).mpr m).2 0 2 3
      rw [Atlas.volume_neg] at v
      linarith
    right
    have e := ((sameShape_iff 1 _ _).mpr m).1
    exact ⟨(e 0 1).trans (Atlas.neg_distance p 2 1),
      (e 0 3).trans (Atlas.neg_distance p 2 3)⟩
  rintro (flat|e)
  · exact ⟨_,Allowed.refl mark,flat_four flat⟩
  rcases Atlas.proper_or_neg (balanced_distances e) with m|m
  · have v := (((sameShape_iff 1 _ _).mpr m).2 0 2 3).trans (volume_swap p)
    exact ⟨_,Allowed.refl mark,flat_four (by linarith only [v])⟩
  exact ⟨swap,swap_allowed,m⟩

theorem exact_edges (h : ∀ i : Fin 4, ‖p i-p (i+1)‖^2 = 1) :
    ¬ Mirror.Chiral mark (encode p) := by
  apply achiral_iff.mpr
  right
  exact ⟨(h 0).trans (by rw [norm_sub_rev]; exact (h 1).symm),
    (by rw [norm_sub_rev (p 0) (p 3)]; exact (h 3).trans (h 2).symm)⟩

assert_kernel_only swap_allowed
assert_kernel_only allowed
assert_kernel_only balanced_distances
assert_kernel_only volume_swap
assert_kernel_only achiral_iff
assert_kernel_only exact_edges
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
