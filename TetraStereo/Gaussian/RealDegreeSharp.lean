import TetraStereo.Gaussian.RealDegreeMerge
import Mathlib.Data.Real.Archimedean

/-!
# Graviterra — sharp interpolation and the identifiability criterion

Two profiles attain the upper and lower envelopes simultaneously on
any chosen unit cell. Integer observations identify the whole real
profile exactly when no two adjacent finite degrees both have mass.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration

variable (p : DegreeLaw) (k : ℕ)

theorem merge_width {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    chord p k t - merged p k (knot k+t) = width p k t := by
  have a : hinge (knot k+t) (knot k) = t := by
    rw [hinge,add_sub_cancel_left,max_eq_left ht.1]
  have b : hinge (knot k+t) (knot k+1) = 0 :=
    max_eq_right (sub_nonpos.mpr (add_le_add le_rfl ht.2))
  rw [merge_formula,polygon_chord p k ht,a,b,add_sub_cancel_left,width]
  rcases le_total (t*p.mass k) ((1-t)*p.mass (k+1)) with le|le
  · have z : (p.mass k+p.mass (k+1))*t - p.mass (k+1) ≤ 0 := by linarith only [le]
    rw [min_eq_left le,max_eq_right z]
    ring
  have z : 0 ≤ (p.mass k+p.mass (k+1))*t - p.mass (k+1) := by linarith only [le]
  rw [min_eq_right le,max_eq_left z]
  ring

theorem sharp :
    ∃ lo hi : ℝ → ℝ, Fits p lo ∧ Fits p hi ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        hi (knot k+t) = chord p k t ∧
        lo (knot k+t) = chord p k t - width p k t ∧
        ∀ f, Fits p f → f (knot k+t) ∈ Icc (lo (knot k+t)) (hi (knot k+t)) := by
  refine ⟨merged p k,polygon p,merged_fits p k,polygon_fits p,?_⟩
  intro t ht
  have a := polygon_chord p k ht
  have b := merge_width p k ht
  refine ⟨a,by linarith only [b],?_⟩
  intro f h
  have c := h.lower (k := k) ht
  exact ⟨by linarith only [b,c],(h.upper ht).trans_eq a.symm⟩

theorem cell {x : ℝ} (hx : 1 ≤ x) : ∃ (i : ℕ) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧ x = knot i+t := by
  let i := ⌊x-1⌋₊
  have a : (i:ℝ) ≤ x-1 := Nat.floor_le (sub_nonneg.mpr hx)
  have b : x-1 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨i,x-knot i,?_,(add_sub_cancel _ _).symm⟩
  unfold knot
  exact ⟨by linarith only [a],by linarith only [b]⟩

theorem identifies :
    (∃! f, Fits p f) ↔ ∀ k, p.mass k = 0 ∨ p.mass (k+1) = 0 := by
  constructor
  · intro unique i
    by_cases a : p.mass i = 0
    · exact Or.inl a
    right
    by_contra b
    have e := unique.unique (merged_fits p i) (polygon_fits p)
    have ht : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    have q := merge_width p i ht
    rw [e,polygon_chord p i ht,sub_self] at q
    have pos : 0 < width p i (1/2) := lt_min
      (mul_pos (by norm_num) ((p.finite_nonneg i).lt_of_ne (Ne.symm a)))
      (mul_pos (by norm_num) ((p.finite_nonneg (i+1)).lt_of_ne (Ne.symm b)))
    exact pos.ne q
  intro isolated
  refine ⟨polygon p,polygon_fits p,?_⟩
  intro f h
  funext x
  rcases le_total x 1 with a|a
  · exact (h.profile.vanish _ a).trans ((polygon_fits p).profile.vanish _ a).symm
  obtain ⟨i,t,ht,rfl⟩ := cell a
  have b := h.lower (k := i) ht
  have w : width p i t ≤ 0 := by
    rcases isolated i with z|z
    · exact (min_le_left _ _).trans_eq (by rw [z,mul_zero])
    exact (min_le_right _ _).trans_eq (by rw [z,mul_zero])
  rw [polygon_chord p i ht]
  exact le_antisymm (h.upper ht) (sub_nonpos.mp (b.trans w))

#print axioms merge_width
#print axioms sharp
#print axioms identifies

end Graviterra.RealDegree
end
