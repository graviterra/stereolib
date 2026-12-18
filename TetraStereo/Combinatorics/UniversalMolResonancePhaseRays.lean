import TetraStereo.Combinatorics.UniversalMolResonancePhaseCone

/-!
# Seven simultaneous bounds on the two lowest spin sectors

Each eigenvector gives a linear expectation as x,y,z vary. We only
require its eigenvalue equation at the original point. In the three
nonscalar blocks the squared column lengths, up to a common factor,
are (9,18,2), (8,1) and (45,72,18,2). Completing squares verifies
seven lower bounds on that same expectation, including singular cases.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

/-- Bounds on the ordered rays 010, 012, 113, 110, 100, 103 and 001. -/
def Rays0 (a b c : ℝ) : Prop :=
  -3/2 ≤ Form a b c 0 1 0 ∧
  -16/3 ≤ Form a b c 0 1 2 ∧
  -15/2 ≤ Form a b c 1 1 3 ∧
  -3/2 ≤ Form a b c 1 1 0 ∧
  -2 ≤ Form a b c 1 0 0 ∧
  -8 ≤ Form a b c 1 0 3 ∧
  -3 ≤ Form a b c 0 0 1

/-- Bounds on the ordered rays 010, 012, 113, 110, 100, 103 and 001. -/
def Rays1 (a b c : ℝ) : Prop :=
  -3/2 ≤ Form a b c 0 1 0 ∧
  -25/6 ≤ Form a b c 0 1 2 ∧
  -11/2 ≤ Form a b c 1 1 3 ∧
  -3/2 ≤ Form a b c 1 1 0 ∧
  -2 ≤ Form a b c 1 0 0 ∧
  -6 ≤ Form a b c 1 0 3 ∧
  -7/3 ≤ Form a b c 0 0 1

private theorem divide (a b c n x y z : ℝ) :
    Form (a/n) (b/n) (c/n) x y z = Form a b c x y z / n := by
  unfold Form
  ring

private theorem scalar (A : Matrix (Fin 1) (Fin 1) ℝ) (E : ℝ) (e : Mode A E) :
    E = A 0 0 := by
  rw [mode_iff_det, Matrix.det_fin_one] at e
  simp [sub_eq_zero] at e
  exact e.symm

private theorem block2 (x y z E : ℝ) (h : Mode (matrices x y z 2) E) :
    ∃ a b c, E = Form a b c x y z ∧ Rays0 a b c := by
  change Mode (n := 3) (Matrix.of fun i j =>
    (x * (cx 2 i j : ℝ) + y * (cy 2 i j : ℝ) + z * (cz 2 i j : ℝ)) / 36) E at h
  obtain ⟨v,nz,ev⟩ := h
  let n := 9*v 0^2 + 18*v 1^2 + 2*v 2^2
  let a := 9*v 0^2 - 36*v 1^2
  let b := 9*v 0^2/2 + 9*v 1^2 - 3*v 2^2
  let c := -45*v 0^2/2 + 18*v 0*v 1 + 6*v 0*v 2 + 6*v 1*v 2
  have pos : 0 < n := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    change v j ≠ 0 at hj
    unfold n
    fin_cases j <;> positivity
  refine ⟨a/n,b/n,c/n,?_,?_⟩
  · rw [divide,eq_div_iff pos.ne']
    have h0 := ev 0
    simp only [Fin.sum_univ_succ] at h0
    change (x * ((36 : ℤ) : ℝ) + y * ((18 : ℤ) : ℝ) + z * ((-90 : ℤ) : ℝ)) / 36 * v 0 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((36 : ℤ) : ℝ)) / 36 * v 1 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((12 : ℤ) : ℝ)) / 36 * v 2 + 0)) = E * v 0 at h0
    push_cast at h0
    have h1 := ev 1
    simp only [Fin.sum_univ_succ] at h1
    change (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((18 : ℤ) : ℝ)) / 36 * v 0 + (
        (x * ((-72 : ℤ) : ℝ) + y * ((18 : ℤ) : ℝ) + z * ((0 : ℤ) : ℝ)) / 36 * v 1 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((6 : ℤ) : ℝ)) / 36 * v 2 + 0)) = E * v 1 at h1
    push_cast at h1
    have h2 := ev 2
    simp only [Fin.sum_univ_succ] at h2
    change (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((54 : ℤ) : ℝ)) / 36 * v 0 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((54 : ℤ) : ℝ)) / 36 * v 1 + (
        (x * ((0 : ℤ) : ℝ) + y * ((-54 : ℤ) : ℝ) + z * ((0 : ℤ) : ℝ)) / 36 * v 2 + 0)) = E * v 2 at h2
    push_cast at h2
    unfold Form a b c n
    linear_combination -9 * v 0 * h0 - 18 * v 1 * h1 - 2 * v 2 * h2
  · unfold Rays0
    simp only [divide,le_div_iff₀ pos]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply sub_nonneg.mp
    all_goals unfold Form a b c n
    · convert (show (0 : ℝ) ≤
          18 * (v 0)^2 +
          36 * (v 1)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          3/10 * (5*v 0 + 12*v 1 + 4*v 2)^2 +
          3/515 * (103*v 1 - 14*v 2)^2 +
          533/309 * (v 2)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          3/2 * (3*v 0 + 6*v 1 + 2*v 2)^2 +
          3/2 * (6*v 1 - v 2)^2 +
          9/2 * (v 2)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          27 * (v 0)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          27 * (v 0)^2 +
          4 * (v 2)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          3/2 * (3*v 0 + 6*v 1 + 2*v 2)^2 +
          3/2 * (6*v 1 - v 2)^2 +
          17/2 * (v 2)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          1/2 * (3*v 0 + 6*v 1 + 2*v 2)^2 +
          1/4 * (12*v 1 - v 2)^2 +
          15/4 * (v 2)^2 by positivity) using 1; ring

private theorem block6 (x y z E : ℝ) (h : Mode (matrices x y z 6) E) :
    ∃ a b c, E = Form a b c x y z ∧ Rays1 a b c := by
  change Mode (n := 2) (Matrix.of fun i j =>
    (x * (cx 6 i j : ℝ) + y * (cy 6 i j : ℝ) + z * (cz 6 i j : ℝ)) / 36) E at h
  obtain ⟨v,nz,ev⟩ := h
  let n := 8*v 0^2 + v 1^2
  let a := 4*v 0^2 - v 1^2
  let b := -4*v 0^2 - v 1^2/2
  let c := -16*v 0^2/3 + 16*v 0*v 1/3 + v 1^2/6
  have pos : 0 < n := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    change v j ≠ 0 at hj
    unfold n
    fin_cases j <;> positivity
  refine ⟨a/n,b/n,c/n,?_,?_⟩
  · rw [divide,eq_div_iff pos.ne']
    have h0 := ev 0
    have h1 := ev 1
    norm_num [Fin.sum_univ_succ,cx,cy,cz] at h0 h1
    unfold Form a b c n
    linear_combination -8 * v 0 * h0 - 1 * v 1 * h1
  · unfold Rays1
    simp only [divide,le_div_iff₀ pos]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply sub_nonneg.mp
    all_goals unfold Form a b c n
    · convert (show (0 : ℝ) ≤
          8 * (v 0)^2 +
          1 * (v 1)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          8/21 * (7*v 0 + 2*v 1)^2 +
          52/21 * (v 1)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          4/7 * (7*v 0 + 2*v 1)^2 +
          31/14 * (v 1)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          12 * (v 0)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          20 * (v 0)^2 +
          1 * (v 1)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          4/9 * (9*v 0 + 2*v 1)^2 +
          67/18 * (v 1)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          8/15 * (5*v 0 + v 1)^2 +
          59/30 * (v 1)^2 by positivity) using 1; ring

private theorem block7 (x y z E : ℝ) (h : Mode (matrices x y z 7) E) :
    ∃ a b c, E = Form a b c x y z ∧ Rays1 a b c := by
  change Mode (n := 4) (Matrix.of fun i j =>
    (x * (cx 7 i j : ℝ) + y * (cy 7 i j : ℝ) + z * (cz 7 i j : ℝ)) / 36) E at h
  obtain ⟨v,nz,ev⟩ := h
  let n := 45*v 0^2 + 72*v 1^2 + 18*v 2^2 + 2*v 3^2
  let a := 45*v 0^2 - 36*v 1^2 - 36*v 2^2
  let b := 45*v 0^2/2 + 36*v 1^2 + 9*v 2^2 - 3*v 3^2
  let c := -165*v 0^2/2 + 30*v 0*v 2 + 10*v 0*v 3 - 48*v 1^2 - 48*v 1*v 2 + 16*v 1*v 3 - 2*v 2*v 3
  have pos : 0 < n := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    change v j ≠ 0 at hj
    unfold n
    fin_cases j <;> positivity
  refine ⟨a/n,b/n,c/n,?_,?_⟩
  · rw [divide,eq_div_iff pos.ne']
    have h0 := ev 0
    simp only [Fin.sum_univ_succ] at h0
    change (x * ((36 : ℤ) : ℝ) + y * ((18 : ℤ) : ℝ) + z * ((-66 : ℤ) : ℝ)) / 36 * v 0 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((0 : ℤ) : ℝ)) / 36 * v 1 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((12 : ℤ) : ℝ)) / 36 * v 2 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((4 : ℤ) : ℝ)) / 36 * v 3 + 0))) = E * v 0 at h0
    push_cast at h0
    have h1 := ev 1
    simp only [Fin.sum_univ_succ] at h1
    change (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((0 : ℤ) : ℝ)) / 36 * v 0 + (
        (x * ((-18 : ℤ) : ℝ) + y * ((18 : ℤ) : ℝ) + z * ((-24 : ℤ) : ℝ)) / 36 * v 1 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((-12 : ℤ) : ℝ)) / 36 * v 2 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((4 : ℤ) : ℝ)) / 36 * v 3 + 0))) = E * v 1 at h1
    push_cast at h1
    have h2 := ev 2
    simp only [Fin.sum_univ_succ] at h2
    change (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((30 : ℤ) : ℝ)) / 36 * v 0 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((-48 : ℤ) : ℝ)) / 36 * v 1 + (
        (x * ((-72 : ℤ) : ℝ) + y * ((18 : ℤ) : ℝ) + z * ((0 : ℤ) : ℝ)) / 36 * v 2 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((-2 : ℤ) : ℝ)) / 36 * v 3 + 0))) = E * v 2 at h2
    push_cast at h2
    have h3 := ev 3
    simp only [Fin.sum_univ_succ] at h3
    change (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((90 : ℤ) : ℝ)) / 36 * v 0 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((144 : ℤ) : ℝ)) / 36 * v 1 + (
        (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((-18 : ℤ) : ℝ)) / 36 * v 2 + (
        (x * ((0 : ℤ) : ℝ) + y * ((-54 : ℤ) : ℝ) + z * ((0 : ℤ) : ℝ)) / 36 * v 3 + 0))) = E * v 3 at h3
    push_cast at h3
    unfold Form a b c n
    linear_combination -45 * v 0 * h0 - 72 * v 1 * h1 - 18 * v 2 * h2 - 2 * v 3 * h3
  · unfold Rays1
    simp only [divide,le_div_iff₀ pos]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply sub_nonneg.mp
    all_goals unfold Form a b c n
    · convert (show (0 : ℝ) ≤
          90 * (v 0)^2 +
          144 * (v 1)^2 +
          36 * (v 2)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          5/9 * (9*v 0 + 6*v 2 + 2*v 3)^2 +
          16/15 * (15*v 1 - 3*v 2 + v 3)^2 +
          1/3060 * (408*v 2 - 41*v 3)^2 +
          305/204 * (v 3)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          5/6 * (9*v 0 + 6*v 2 + 2*v 3)^2 +
          4/7 * (21*v 1 - 6*v 2 + 2*v 3)^2 +
          1/1050 * (150*v 2 - 43*v 3)^2 +
          31/50 * (v 3)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          135 * (v 0)^2 +
          108 * (v 1)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          135 * (v 0)^2 +
          108 * (v 1)^2 +
          4 * (v 3)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          5/6 * (9*v 0 + 6*v 2 + 2*v 3)^2 +
          4/7 * (21*v 1 - 6*v 2 + 2*v 3)^2 +
          1/1050 * (150*v 2 - 43*v 3)^2 +
          231/50 * (v 3)^2 by positivity) using 1; ring
    · convert (show (0 : ℝ) ≤
          5/18 * (9*v 0 + 6*v 2 + 2*v 3)^2 +
          8/15 * (15*v 1 - 3*v 2 + v 3)^2 +
          1/6120 * (408*v 2 - 41*v 3)^2 +
          1121/408 * (v 3)^2 by positivity) using 1; ring

theorem rays0 (x y z : ℝ) : ∃ a b c, low x y z 0 = Form a b c x y z ∧ Rays0 a b c := by
  obtain ⟨b,hb,he⟩ := (bottom_isLeast (matrices x y z) 0).1
  have cases : ∀ i, spin i = 0 → i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases cases b hb with rfl|rfl|rfl
  · refine ⟨-1,-1/2,-3/2,?_,by norm_num [Rays0,Form]⟩
    have eq := scalar (matrices x y z 0) _ he
    unfold low
    rw [eq]
    norm_num [matrices,cx,cy,cz,Form]; ring
  · refine ⟨-1,-1/2,-1/2,?_,by norm_num [Rays0,Form]⟩
    have eq := scalar (matrices x y z 1) _ he
    unfold low
    rw [eq]
    norm_num [matrices,cx,cy,cz,Form]; ring
  · exact block2 x y z _ he

theorem rays1 (x y z : ℝ) : ∃ a b c, low x y z 1 = Form a b c x y z ∧ Rays1 a b c := by
  obtain ⟨b,hb,he⟩ := (bottom_isLeast (matrices x y z) 1).1
  have cases : ∀ i, spin i = 1 → i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide +kernel
  rcases cases b hb with rfl|rfl|rfl|rfl|rfl
  · refine ⟨-1/2,1/2,-1,?_,by norm_num [Rays1,Form]⟩
    have eq := scalar (matrices x y z 3) _ he
    unfold low
    rw [eq]
    norm_num [matrices,cx,cy,cz,Form]; ring
  · refine ⟨1/2,-1/2,-1,?_,by norm_num [Rays1,Form]⟩
    have eq := scalar (matrices x y z 4) _ he
    unfold low
    rw [eq]
    norm_num [matrices,cx,cy,cz,Form]; ring
  · refine ⟨-1,-1/2,1/2,?_,by norm_num [Rays1,Form]⟩
    have eq := scalar (matrices x y z 5) _ he
    unfold low
    rw [eq]
    norm_num [matrices,cx,cy,cz,Form]; ring
  · exact block6 x y z _ he
  · exact block7 x y z _ he

assert_kernel_only rays0
assert_kernel_only rays1
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
