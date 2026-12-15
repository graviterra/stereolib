import TetraStereo.Combinatorics.UniversalOrbitGeometrySign

/-!
# Sharp candidate coordinates when three labelled anchors are independent

For a fixed noncollinear triangle, one signed determinant per remaining
vertex detects every chiral configuration. No lower bound is used here.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit
open Cell
variable {α β : Type}

open UniversalStereo HexagonStrip HexagonCage Mirror
namespace Anchor
variable {I : Type}

def Independent (a b c : I) (p : I → V) :=
  ∃ v : V, det (p b-p a) (p c-p a) v ≠ 0

theorem vanish {u v w x y z : V} (ind : det u v w ≠ 0)
    (hx : det u v x = 0) (hy : det u v y = 0) (hz : det u v z = 0) :
    det x y z = 0 := by
  apply (mul_eq_zero.mp _).resolve_left ind
  rw [show det u v w * det x y z =
      det w y z * det u v x + det x w z * det u v y + det x y w * det u v z by
        unfold det; ring,hx,hy,hz]
  ring

variable (a b c : I) (p : I → V)

theorem plane (ind : Independent a b c p) :
    Proper p (-p) ↔ ∀ i, volumeAt a p b c i = 0 := by
  constructor
  · intro h i
    have e := ((sameShape_iff a _ _).mpr h).2 b c i
    rw [Atlas.volume_neg] at e
    linarith only [e]
  intro h
  obtain ⟨w,hw⟩ := ind
  refine (sameShape_iff a _ _).mp ⟨fun i j => (Atlas.neg_distance _ i j).symm,?_⟩
  intro i j k
  have z : volumeAt a p i j k = 0 := vanish hw (h i) (h j) (h k)
  rw [Atlas.volume_neg,z,neg_zero]

variable (m : Marking I) (labels : Function.Injective m.kind)
include labels

theorem marked {x y : XYZ I → ℝ} (e : orbit m false x = orbit m false y) :
    Proper (decode x) (decode y) := by
  obtain ⟨π,h,t⟩ := orbit_proper_iff.mp e
  have id' : π = Equiv.refl I := Equiv.ext fun i => labels (h.1 i)
  subst π
  exact t

theorem signed (i : I) :
    Pseudoscalar m Set.univ (fun x => volumeAt a (decode x) b c i) := by
  have he : (fun x => volumeAt a (decode x) b c i) =
      fun x => (anchoredVolume a b c i).eval x := by simp
  refine ⟨by rw [he]; exact (Energy.continuous_eval _).continuousOn,?_,?_⟩
  · intro x _ y _ h
    exact (((sameShape_iff a _ _).mpr (marked m labels h)).2 b c i).symm
  intro x _ y _ h
  exact (((sameShape_iff a _ _).mpr (marked m labels h)).2 b c i).trans
    (Atlas.volume_neg a (decode x) b c i)

theorem detects (x : XYZ I → ℝ) (ind : Independent a b c (decode x)) :
    Chiral m x ↔ ∃ i : {i : I // i ≠ a ∧ i ≠ b ∧ i ≠ c}, volumeAt a (decode x) b c i.val ≠ 0 := by
  rw [chiral_injective m x labels,plane a b c _ ind]
  constructor
  · intro h
    push Not at h
    obtain ⟨i,h⟩ := h
    refine ⟨⟨i,?_,?_,?_⟩,h⟩ <;> rintro rfl <;> apply h <;> simp [volumeAt,det] <;> ring
  rintro ⟨i,h⟩ e
  exact h (e _)

assert_kernel_only vanish
assert_kernel_only plane
assert_kernel_only marked
assert_kernel_only signed
assert_kernel_only detects
end Anchor
end TetraStereo.Combinatorics.Universal.Choice.Orbit
