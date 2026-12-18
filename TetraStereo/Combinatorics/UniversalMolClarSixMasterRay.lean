import TetraStereo.Combinatorics.UniversalMolClarSixMasterAxis

/-! # Adding an imaginary anchor near the origin
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Complex
variable {D T : Finset ℂ} {z : ℂ} {x : ℝ}

theorem Line.erase (l : Line D) (z : ℂ) : Line (D.erase z) :=
  ⟨fun _ h => l.above _ (mem_erase.mp h).2,fun _ h => l.neg _ (mem_erase.mp h).2⟩

theorem Line.square (l : Line D) (e : z ∈ D) : (z^2).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [map_pow,l.neg _ e,neg_sq]

theorem Line.disjoint (l : Line D) (a : Above T) : Disjoint D (T.image root) := by
  apply disjoint_left.mpr
  intro z u v
  obtain ⟨x,h,rfl⟩ := mem_image.mp v
  have e := l.square u
  rw [root_square] at e
  exact (a _ h).ne' e

theorem upright_line (n : ℕ) : Line (upright n) :=
  ⟨upright_above n,fun _ h => upright_neg h⟩

def ray (x : ℝ) := (x : ℂ)*I

theorem ray_im (x : ℝ) : (ray x).im = x := by simp [ray]

theorem ray_sq (x : ℝ) : (ray x ^ 2).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [map_pow,show conj (ray x) = -ray x by simp [ray],neg_sq]

theorem ray_norm (x : ℝ) (a : 0 < x) : ‖ray x‖ = x := by simp [ray,abs_of_pos a]

theorem ray_new (n : ℕ) (p : x < 1) : ray x ∉ upright n := by
  intro h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  have b := congrArg Complex.im e
  simp [ray] at b
  linarith [show 0 ≤ (j.val : ℝ) by positivity]

theorem ray_line (n : ℕ) (a : 0 < x) : Line (insert (ray x) (upright n)) := by
  refine ⟨insert_above (by rwa [ray_im]) (upright_above n),?_⟩
  intro z h
  rcases mem_insert.mp h with rfl|h
  · simp [ray]
  exact upright_neg h

assert_kernel_only ray_new
assert_kernel_only ray_line
end
end TetraStereo.Clar.Six.Master
