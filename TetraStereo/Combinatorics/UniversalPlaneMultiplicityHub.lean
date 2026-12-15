import TetraStereo.Combinatorics.UniversalPlaneAssembly
import TetraStereo.Combinatorics.UniversalPlaneNAECount

/-!
# The two independent hub positions in an exact distance assembly

A squared leg length strictly above 5/2 leaves two choices for every
satisfied clause. They lie on opposite sides of the plane of the
literal sites. The squared distance to the second-axis anchor, which
is not a requested edge, distinguishes them even modulo reflections.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies.Multiplicity
open NAE HexagonStrip HexagonCage
noncomputable section

variable {n m : ℕ} {t d : ℝ} {a b c : Bool}

def side (d : ℝ) (a c u : Bool) : ℝ :=
  if u then Real.sqrt (d - Hub.threshold a c) else -Real.sqrt (d - Hub.threshold a c)

def site (t d : ℝ) (a b c u : Bool) : V :=
  !₂[Hub.point t a b c 0,side d a c u,Hub.point t a b c 2]

private theorem margin (hd : 5/2 < d) (a c : Bool) : 0 < d - Hub.threshold a c := by
  unfold Hub.threshold
  split <;> linarith

theorem side_ne (hd : 5/2 < d) (a c u : Bool) : side d a c u ≠ 0 := by
  have h := (Real.sqrt_pos.mpr (margin hd a c)).ne'
  cases u
  · exact neg_ne_zero.mpr h
  exact h

theorem site_iff (hd : 5/2 < d) {q : V} :
    Hub.AtSq t d a b c q ↔ ¬ (a = b ∧ b = c) ∧ ∃ u, q = site t d a b c u := by
  rw [Hub.atSq_iff]
  constructor
  · rintro ⟨ok,x,z,e⟩
    have sq : (q 1)^2 = Real.sqrt (d - Hub.threshold a c)^2 := by
      rw [Real.sq_sqrt (margin hd a c).le]
      linarith only [e]
    have y : ∃ u, q 1 = side d a c u := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
      · exact ⟨true,h⟩
      exact ⟨false,h⟩
    obtain ⟨u,hu⟩ := y
    refine ⟨ok,u,?_⟩
    ext i
    fin_cases i
    · exact x
    · exact hu
    exact z
  rintro ⟨ok,u,rfl⟩
  refine ⟨ok,rfl,rfl,?_⟩
  change d = Hub.threshold a c + (side d a c u)^2
  cases u <;> simp [side,Real.sq_sqrt (margin hd a c).le]

theorem side_detected (hd : 5/2 < d) {u v : Bool}
    (eq : ‖site t d a b c u - !₂[0,1,0]‖^2 = ‖site t d a b c v - !₂[0,1,0]‖^2) :
    u = v := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,
    Fin.sum_univ_three] at eq
  simp only [Real.norm_eq_abs,sq_abs] at eq
  have y : (side d a c u - 1)^2 = (side d a c v - 1)^2 :=
    add_left_cancel (add_right_cancel eq)
  have pos := Real.sqrt_pos.mpr (margin hd a c)
  cases u <;> cases v <;> first | rfl | (simp only [side,↓reduceIte,Bool.false_eq_true] at y; linarith)

variable (C : Fin m → Clause n)

def expanded (s : Fin n → Bool) := (extension C s).choose

theorem original (s : Fin n → Bool) (l : Literal n) :
    eval (expanded C s) (origin m l) = eval s l := (extension C s).choose_spec.1 l

theorem copied (s : Fin n → Bool) (j : Fin m) (k : Fin 3) :
    eval (expanded C s) (slot n j k) = eval s (pick (C j) k) :=
  (extension C s).choose_spec.2 j k

theorem expanded_injective : Function.Injective (expanded C) := by
  intro s r eq
  funext i
  have h := original C s (i,false)
  rw [eq,original] at h
  exact h.symm

theorem forced {g : Fin (n+3*m) → Bool} (w : Wired C (NAE.point (bits g))) :
    ∃ s, g = expanded C s := by
  obtain ⟨s,baseEq⟩ := restriction m g
  refine ⟨s,?_⟩
  funext i
  by_cases h : i.val < n
  · let l : Literal n := (⟨i.val,h⟩,false)
    have eq : i = (origin m l).1 := Fin.ext rfl
    rw [eq]
    exact (baseEq l).trans (original C s l).symm
  let j : Fin m := ⟨(i.val-n)/3,by omega⟩
  let k : Fin 3 := ⟨(i.val-n)%3,by omega⟩
  have eq : i = (slot n j k).1 := Fin.ext (by dsimp [slot,j,k]; omega)
  rw [eq]
  exact ((wired_iff C g).mp w j k).trans ((baseEq _).trans (copied C s j k).symm)

assert_kernel_only side_ne
assert_kernel_only site_iff
assert_kernel_only side_detected
assert_kernel_only forced
assert_kernel_only expanded_injective
end
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies.Multiplicity
