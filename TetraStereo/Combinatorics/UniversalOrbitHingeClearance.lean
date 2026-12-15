import TetraStereo.Combinatorics.UniversalOrbitHingeFrame

/-!
# Clearance between straight edges in arbitrary unit frameworks

Interpolating a squared distance loses at most a quarter of the
squared edge length. Applying this separately to both segments proves
an explicit clearance guarantee using only six vertex distances.
In particular the five-membered ring remains embedded throughout
its entire feasible set.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

variable {x y z w : ℝ}

open HexagonCage Set

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B C D : E} {L U W s t : ℝ}

theorem interpolate (ab : ‖A-B‖^2 ≤ U) (ac : L ≤ ‖A-C‖^2) (bc : L ≤ ‖B-C‖^2)
    (hs : s ∈ Icc (0:ℝ) 1) :
    L - U/4 ≤ ‖A + s • (B-A) - C‖^2 := by
  have step :
      ‖A + s • (B-A) - C‖^2 =
        (1-s)*‖A-C‖^2 + s*‖B-C‖^2 - s*(1-s)*‖A-B‖^2 := by
    rw [show A + s • (B-A) - C = (A-C) + s • (B-A) by module,
      show B-C = (A-C) + (B-A) by module,norm_add_sq_real,norm_add_sq_real,
      real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_rev A B]
    ring
  have cost : s*(1-s)*‖A-B‖^2 ≤ (1/4)*‖A-B‖^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (s-1/2)]) (sq_nonneg _)
  rw [step]
  linarith only [mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left bc hs.1,cost,ab]

theorem clearance (ab : ‖A-B‖^2 ≤ U) (cd : ‖C-D‖^2 ≤ W)
    (ac : L ≤ ‖A-C‖^2) (bc : L ≤ ‖B-C‖^2)
    (ad : L ≤ ‖A-D‖^2) (bd : L ≤ ‖B-D‖^2)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    L - (U+W)/4 ≤ ‖A + s • (B-A) - (C + t • (D-C))‖^2 := by
  have c := interpolate ab ac bc hs
  have d := interpolate ab ad bd hs
  rw [norm_sub_rev] at c d
  rw [norm_sub_rev,show L-(U+W)/4 = L-U/4-W/4 by ring]
  exact interpolate cd c d ht

theorem adjacent (ab : ‖A-B‖^2 = 1) (cb : ‖C-B‖^2 = 1)
    (ac : ‖A-C‖^2 ∈ Icc (1:ℝ) 3) (e : A + s • (B-A) = B + t • (C-B)) :
    s = 1 ∧ t = 0 := by
  have e' : (1-s) • (A-B) = t • (C-B) := by
    linear_combination (norm := module) e
  have len := congrArg (fun z : E => ‖z‖^2) e'
  simp only [norm_smul,mul_pow,ab,cb,Real.norm_eq_abs,sq_abs,mul_one] at len
  suffices t = 0 by
    rw [this,zero_pow (by decide : 2 ≠ 0)] at len
    exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp len)).symm,this⟩
  by_contra ne
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp len with r|r
  · rw [r] at e'
    have eq := smul_right_injective E ne e'
    rw [sub_left_inj] at eq
    have low := ac.1
    rw [eq,sub_self,norm_zero] at low
    norm_num at low
  rw [r,neg_smul,← smul_neg] at e'
  have eq := smul_right_injective E ne e'
  have high := ac.2
  rw [show A-C = (A-B) - (C-B) by module,← eq,sub_neg_eq_add,← two_smul ℝ,
    norm_smul,mul_pow,ab] at high
  norm_num at high
end

variable {p : Fin 5 → V} {i j k : Fin 5} {s t : ℝ}

theorem distances (h : Realizes constraints p) (ne : i ≠ j) :
    ‖p i-p j‖^2 ∈ Icc (1:ℝ) 3 := by
  obtain ⟨x,y,z,w,g,m⟩ := align h
  rw [Plane.proper_distances m]
  refine ⟨g.spaced i j ne,?_⟩
  fin_cases i <;> fin_cases j <;> simp [pose,normXYZ]
  all_goals linarith only [g.1,g.2.1,g.2.2,g.positive,g.swap.positive]

theorem unit (h : Realizes constraints p) (i : Fin 5) : ‖p i-p (i+1)‖^2 = 1 := by
  obtain ⟨_,op,pt,tu,uq,qo,_⟩ := (equations _).mp h
  fin_cases i
  · rw [norm_sub_rev]; exact op
  · rw [norm_sub_rev]; exact pt
  · exact tu
  · exact uq
  exact qo

theorem gap (h : Realizes constraints p) (ik : i ≠ k) (il : i ≠ k+1) (jk : i+1 ≠ k)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    1/2 ≤ ‖p i + s • (p (i+1)-p i) - (p k + t • (p (k+1)-p k))‖^2 := by
  have g := clearance (unit h i).le (unit h k).le (distances h ik).1
    (distances h jk).1 (distances h il).1 (distances h (mt add_right_cancel ik)).1 hs ht
  linarith only [g]

theorem separated (h : Realizes constraints p) (ik : i ≠ k) (il : i ≠ k+1) (jk : i+1 ≠ k) :
    Separated (p i) (p (i+1)) (p k) (p (k+1)) := by
  intro s t hs ht e
  have g := gap h ik il jk hs ht
  rw [e,sub_self,norm_zero] at g
  norm_num at g

theorem corner (h : Realizes constraints p) (i : Fin 5)
    (e : p i + s • (p (i+1)-p i) = p (i+1) + t • (p (i+1+1)-p (i+1))) :
    s = 1 ∧ t = 0 := by
  exact adjacent (unit h i) (by rw [norm_sub_rev]; exact unit h (i+1))
    (distances h (by fin_cases i <;> decide)) e

assert_kernel_only interpolate
assert_kernel_only clearance
assert_kernel_only adjacent
assert_kernel_only distances
assert_kernel_only unit
assert_kernel_only gap
assert_kernel_only separated
assert_kernel_only corner
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
