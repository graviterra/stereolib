import TetraStereo.Combinatorics.UniversalMolResonancePhaseDecoupled
import TetraStereo.Combinatorics.UniversalMolResonancePhasePanelBAux
import TetraStereo.Combinatorics.UniversalMolResonancePhaseRayleigh

/-!
# The proposed triplet energy on the entire coupling domain

The zero-field expression in Eq. (20) of arXiv:2011.12266v1 is affine
in the base exchange y. It agrees with a root of the quartic only in an
exceptional union of planes. Evaluating the determinant on the proposed energy
gives the exact obstruction. A shift below that energy determines which
side of it contains the true lowest triplet. The final classification
`all_signed` uses only linear inequalities on the three exchanges.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Obstruction

noncomputable section

def radical (x z : ℝ) : ℝ := Real.sqrt (9*x^2 - 10*x*z + 5*z^2)

/-- The FI1₄ expression in the preprint, before the field shift −B. -/
def printed (x y z : ℝ) : ℝ := (y-x)/2 - z - radical x z/2

private theorem square (x z : ℝ) :
    radical x z ^ 2 = 9*x^2 - 10*x*z + 5*z^2 := by
  apply Real.sq_sqrt
  nlinarith only [sq_nonneg (x-z),sq_nonneg x]

private def Q (x z t : ℝ) : ℝ :=
  t^2 + (radical x z - 3*(x-z)/2)*t + 3*(x-z)*(3*x-z-radical x z)/4

private def C (x z t : ℝ) : ℝ :=
  t^3 + (3*radical x z + z)*t^2/2 +
  (2*radical x z*z + 18*x^2 - 19*x*z + 9*z^2)*t/4 +
  z*(x-z)*(radical x z + 3*x-5*z)/8

private theorem det6 (x y z t : ℝ) :
    (matrices x y z 6 - (printed x y z - t) • 1).det = Q x z (t+x-y) := by
  rw [Matrix.det_fin_two]
  norm_num [matrices,cx,cy,cz,Matrix.one_apply]
  unfold printed Q
  linear_combination (1/4) * square x z

set_option maxHeartbeats 2500000 in
private theorem det7 (x y z t : ℝ) :
    (matrices x y z 7 - (printed x y z - t) • 1).det =
      t * (t + radical x z) * Q x z t + 2*(x-y)*C x z t := by
  rw [PanelB.det4]
  simp only [matrices,cx,cy,cz,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,show (3 : Fin 4) = Fin.succ 2 by rfl,show (2 : Fin 4) = Fin.succ 1 by rfl,
    show (2 : Fin 3) = Fin.succ 1 by rfl,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  norm_num [Fin.ext_iff]
  unfold printed Q C
  linear_combination ((radical x z ^ 2 + 8 * radical x z * t + radical x z * x -
    4 * radical x z * y + 3 * radical x z * z + 8*t^2 + 18*t*x - 24*t*y +
    6*t*z + 2*x*z - 4*y*z - 2*z^2)/16) * square x z

/-- Exact determinant obstruction in the quartet of spin-one modes. -/
theorem obstruction (x y z : ℝ) :
    (matrices x y z 7 - printed x y z • 1).det =
      z * (x-y) * (x-z) * (radical x z + 3*x - 5*z) / 4 := by
  have h := det7 x y z 0
  rw [sub_zero] at h
  rw [h]
  unfold C
  ring

private theorem radical_pos {x z : ℝ} (hz : z ≠ 0) : 0 < radical x z := by
  apply Real.sqrt_pos.mpr
  nlinarith only [sq_nonneg (9*x-5*z),sq_pos_of_ne_zero hz]

private theorem gap_pos {x z : ℝ} (hz : 0 < z ∨ x ≤ z ∧ z < 0) :
    3*(x-z) < radical x z := by
  have h := radical_pos (x := x) (z := z) (by rcases hz with hz|⟨_,hz⟩ <;> linarith)
  rcases hz with hz|hz
  · by_cases d : x ≤ z
    · linarith
    have g := mul_pos hz (show 0 < 2*x-z by linarith)
    by_contra! n
    nlinarith only [square x z,g,mul_nonneg (sub_nonneg.mpr n)
      (show 0 ≤ 3*(x-z) + radical x z by linarith)]
  · linarith [hz.1]

private theorem qgap {x z : ℝ} (hz : 0 < z ∨ x ≤ z ∧ z < 0) (hne : x ≠ z) :
    0 < (x-z)*(3*x-z-radical x z) := by
  have r := radical_pos (x := x) (z := z) (by rcases hz with hz|⟨_,hz⟩ <;> linarith)
  rcases hz with hz|⟨h,hz⟩
  · rcases lt_or_gt_of_ne hne with g | g
    · apply mul_pos_of_neg_of_neg (sub_neg.mpr g)
      by_contra! neg
      nlinarith only [square x z, mul_pos hz (sub_pos.mpr g),
        mul_nonneg neg (show 0 ≤ 3*x-z+radical x z by linarith)]
    · apply mul_pos (sub_pos.mpr g)
      by_contra! neg
      nlinarith only [square x z, mul_pos hz (sub_pos.mpr g),
        mul_nonpos_of_nonpos_of_nonneg neg (show 0 ≤ 3*x-z+radical x z by linarith)]
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne h hne)) (by linarith)

private theorem obstruction_pos {x z : ℝ} (hz : 0 < z ∨ x ≤ z ∧ z < 0) (hne : x ≠ z) :
    0 < z*(x-z)*(radical x z+3*x-5*z) := by
  have r := radical_pos (x := x) (z := z) (by rcases hz with hz|⟨_,hz⟩ <;> linarith)
  rcases lt_or_gt_of_ne (mul_ne_zero (show z ≠ 0 by rcases hz with hz|⟨_,hz⟩ <;> linarith)
    (sub_ne_zero.mpr hne)) with g | g
  · apply mul_pos_of_neg_of_neg g
    have b : 0 < 5*z-3*x := by
      rcases hz with hz|⟨h,hz⟩
      · have u : x < z := by
          by_contra! n
          exact g.not_ge (mul_nonneg hz.le (sub_nonneg.mpr n))
        linarith
      · exact False.elim (g.not_ge (mul_nonneg_of_nonpos_of_nonpos hz.le (sub_nonpos.mpr h)))
    by_contra! neg
    nlinarith only [square x z,g,
      mul_nonneg neg (show 0 ≤ radical x z + (5*z-3*x) by linarith)]
  · apply mul_pos g
    by_contra! neg
    nlinarith only [square x z,g,
      mul_nonpos_of_nonpos_of_nonneg neg (show 0 ≤ radical x z + (5*z-3*x) by linarith)]

/-- The quartic contains the proposed energy on exactly three planes. -/
theorem quartic_signed (x y z : ℝ) :
    Mode (matrices x y z 7) (printed x y z) ↔ z = 0 ∨ x = y ∨ x = z := by
  rw [mode_iff_det,obstruction]
  by_cases h : x = z
  · simp [h]
  by_cases hz : z = 0
  · simp [hz]
  have g : radical x z+3*x-5*z ≠ 0 := by
    intro e
    have sq := square x z
    rw [show radical x z = 5*z-3*x by linarith] at sq
    exact mul_ne_zero hz (sub_ne_zero.mpr h) (by linarith)
  simp [h,hz,g,sub_eq_zero]

theorem quartic_iff (x y z : ℝ) (hz : z ≠ 0) :
    Mode (matrices x y z 7) (printed x y z) ↔ x = y ∨ x = z := by
  simp [quartic_signed,hz]

private theorem q_pos {x z t : ℝ} (hz : 0 < z ∨ x ≤ z ∧ z < 0) (ht : 0 < t) :
    0 < Q x z t := by
  have k : 0 ≤ (x-z)*(3*x-z-radical x z) := by
    by_cases h : x=z
    · simp [h]
    exact (qgap hz h).le
  have a : 0 < radical x z - 3*(x-z)/2 := by
    linarith only [gap_pos (x := x) hz,radical_pos (x := x) (z := z) (by rcases hz with hz|⟨_,hz⟩ <;> linarith)]
  unfold Q
  linarith only [sq_pos_of_pos ht,mul_pos a ht,k]

private theorem c_nonneg {x z t : ℝ} (hz : 0 < z ∨ x ≤ z ∧ z < 0) (ht : 0 ≤ t) :
    0 ≤ C x z t := by
  have r := radical_pos (x := x) (z := z) (by rcases hz with hz|⟨_,hz⟩ <;> linarith)
  have k : 0 ≤ z*(x-z)*(radical x z+3*x-5*z) := by
    by_cases h : x=z
    · simp [h]
    exact (obstruction_pos hz h).le
  have g : 0 < 2*radical x z*z + 18*x^2 - 19*x*z + 9*z^2 := by
    nlinarith only [square x z, sq_nonneg (radical x z+z),sq_nonneg (2*x-z),
      sq_pos_of_ne_zero (show z ≠ 0 by rcases hz with hz|⟨_,hz⟩ <;> linarith)]
  have rz : 0 < radical x z + z := by
    by_contra! n
    nlinarith only [square x z,sq_nonneg (9*x-5*z),sq_pos_of_pos r,
      mul_nonpos_of_nonpos_of_nonneg n (show 0 ≤ radical x z-z by linarith)]
  unfold C
  linarith only [pow_nonneg ht 3, mul_nonneg (show 0 ≤ 3*radical x z+z by linarith)
    (sq_nonneg t), mul_nonneg g.le ht,k]

private theorem scalar (M : Matrix (Fin 1) (Fin 1) ℝ) (E : ℝ) :
    Mode M E ↔ E = M 0 0 := by
  rw [mode_iff_det,Matrix.det_fin_one]
  simp [sub_eq_zero]
  exact eq_comm

/-- Below the diagonal, no spin-one block reaches or crosses the
reported energy except at a root of the quartic obstruction. -/
private theorem floor (x y z E : ℝ) (hz : 0 < z ∨ x ≤ z ∧ z < 0) (hy : y ≤ x)
    (hm : E ∈ energies (matrices x y z) 1) :
    printed x y z < E ∨ (printed x y z = E ∧ (x = y ∨ x = z)) := by
  obtain ⟨b,hb,mode⟩ := hm
  have r := radical_pos (x := x) (z := z) (by rcases hz with hz|⟨_,hz⟩ <;> linarith)
  have g := gap_pos (x := x) hz
  have cases1 : ∀ b : Block, spin b = 1 →
      b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by decide +kernel
  by_cases hp : printed x y z < E
  · exact Or.inl hp
  right
  let t := printed x y z - E
  have he : printed x y z - t = E := by unfold t; ring
  have ht : 0 ≤ t := sub_nonneg.mpr (le_of_not_gt hp)
  rcases cases1 b hb with rfl|rfl|rfl|rfl|rfl
  · rw [scalar] at mode
    norm_num [matrices,cx,cy,cz] at mode
    unfold printed at hp
    linarith
  · rw [scalar] at mode
    norm_num [matrices,cx,cy,cz] at mode
    unfold printed at hp
    linarith
  · rw [scalar] at mode
    norm_num [matrices,cx,cy,cz] at mode
    unfold printed at hp
    linarith
  · rw [mode_iff_det] at mode
    have d := det6 x y z t
    rw [he, mode] at d
    by_cases h : 0 < t+x-y
    · exact False.elim ((q_pos hz h).ne d)
    exact ⟨by linarith,Or.inl (by linarith)⟩
  · by_cases h : 0 < t
    · rw [mode_iff_det] at mode
      have d := det7 x y z t
      rw [he, mode] at d
      exact False.elim ((add_pos_of_pos_of_nonneg
        (mul_pos (mul_pos h (add_pos h r)) (q_pos hz h))
        (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hy))
          (c_nonneg hz ht))).ne d)
    have e : printed x y z = E := by linarith
    rw [← e] at mode
    exact ⟨e,(quartic_iff x y z (by rcases hz with hz|⟨_,hz⟩ <;> linarith)).mp mode⟩

private def weights : Fin 4 → ℝ := ![180,288,72,8]

private def action7 (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (x * (cx 7 i j : ℝ) + y * (cy 7 i j : ℝ) + z * (cz 7 i j : ℝ)) / 36

set_option maxHeartbeats 1500000 in
private theorem bound7 (x y z : ℝ) (v : Fin 4 → ℝ) (nz : v ≠ 0) :
    ∃ E, Mode (matrices x y z 7) E ∧ E * (∑ i, weights i * v i ^ 2) ≤
      ∑ i, weights i * v i * ∑ j, action7 x y z i j * v j := by
  have hp : ∀ i, 0 < weights i := by
    intro i
    fin_cases i <;> norm_num [weights]
  have hs : ∀ i j, weights i * action7 x y z i j = weights j * action7 x y z j i := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [weights,action7,cx,cy,cz] <;> ring
  exact trial (action7 x y z) weights v hp hs nz

/- The y derivative of the shifted quartic block is diagonal with
entries (0, 0, 0, −2). Reuse the mode at y = x as a trial vector. -/
set_option maxHeartbeats 2500000 in
private theorem trial_at_diagonal (x y z : ℝ) (hz : z ≠ 0) (hy : x ≤ y) :
    ∃ E, Mode (matrices x y z 7) E ∧ E ≤ printed x y z := by
  have mp : Mode (action7 x x z) (printed x x z) :=
    (quartic_iff x x z hz).mpr (.inl rfl)
  obtain ⟨v,nz,eq⟩ := mp
  obtain ⟨E,mode,bound⟩ := bound7 x y z v nz
  refine ⟨E,mode,?_⟩
  have hp : ∀ i, 0 < weights i := by
    intro i
    fin_cases i <;> norm_num [weights]
  have pos : 0 < ∑ i, weights i * v i ^ 2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (sq_nonneg (v j)))
      ⟨i,Finset.mem_univ _,mul_pos (hp i) (sq_pos_of_ne_zero hi)⟩
  by_contra! neg
  have deficit := mul_pos (sub_pos.mpr neg) pos
  have diag : (∑ i, weights i * v i * ∑ j, action7 x x z i j * v j) =
      printed x x z * (∑ i, weights i * v i ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eq i]
    ring
  have s := mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg (v (Fin.succ 2)))
  norm_num [Fin.sum_univ_succ,weights,action7,cx,cy,cz,printed] at diag bound deficit
  linarith only [bound,deficit,diag,s]

/-- Above the diagonal the printed energy is always too high. On x = z
the quartic still has this mode, but block 6 contains a lower one. -/
theorem above (x y z : ℝ) (hz : z ≠ 0) (hy : x < y) :
    low x y z 1 < printed x y z := by
  by_cases h : x = z
  · have m : Mode (matrices x y z 6) (printed x y z - (y - x)) := by
      rw [mode_iff_det,det6,show y-x+x-y = 0 by ring]
      simp [Q,h]
    exact lt_of_le_of_lt ((bottom_isLeast (matrices x y z) 1).2 ⟨6,rfl,m⟩)
      (sub_lt_self _ (sub_pos.mpr hy))
  obtain ⟨E,m,hE⟩ := trial_at_diagonal x y z hz hy.le
  have ne : E ≠ printed x y z := by
    intro e
    rw [e] at m
    exact h (((quartic_iff x y z hz).mp m).resolve_left hy.ne)
  exact lt_of_le_of_lt ((bottom_isLeast (matrices x y z) 1).2 ⟨7,rfl,m⟩)
    (lt_of_le_of_ne hE ne)

/-- Exact comparison through all five spin-one blocks for positive inter-triangle
exchange or x ≤ z < 0. No sign restriction on x or y is needed. -/
theorem comparison_signed (x y z : ℝ) (hz : 0 < z ∨ x ≤ z ∧ z < 0) :
    (low x y z 1 < printed x y z ↔ x < y) ∧
    (low x y z 1 = printed x y z ↔ x = y ∨ (x = z ∧ y ≤ x)) ∧
    (printed x y z < low x y z 1 ↔ y < x ∧ x ≠ z) := by
  have hn : z ≠ 0 := by rcases hz with hz|⟨_,hz⟩ <;> linarith
  rcases lt_or_ge x y with hy|hy
  · have h := above x y z hn hy
    simp [h,hy,h.ne,hy.ne,not_le.mpr hy,not_lt.mpr hy.le,not_lt.mpr h.le]
  have bound := floor x y z (low x y z 1) hz hy (bottom_isLeast (matrices x y z) 1).1
  rcases bound with h|⟨e,root⟩
  · have r : ¬(x = y ∨ x = z) := by
      intro root
      exact (not_le.mpr h) ((bottom_isLeast (matrices x y z) 1).2
        ⟨7,rfl,(quartic_iff x y z hn).mpr root⟩)
    have nx : x ≠ z := fun c => r (.inr c)
    have ny : x ≠ y := fun c => r (.inl c)
    have l := lt_of_le_of_ne hy (Ne.symm ny)
    simp [h,h.ne',ny,nx,l,not_lt.mpr h.le,not_lt.mpr hy]
  · rcases root with a|a
    · subst y
      simp [e]
    · subst z
      simp [e,hy,not_lt.mpr hy]


/-- Exact comparison through all five spin-one blocks for positive
inter-triangle exchange. No sign restriction on x or y is needed. -/
theorem comparison (x y z : ℝ) (hz : 0 < z) :
    (low x y z 1 < printed x y z ↔ x < y) ∧
    (low x y z 1 = printed x y z ↔ x = y ∨ (x = z ∧ y ≤ x)) ∧
    (printed x y z < low x y z 1 ↔ y < x ∧ x ≠ z) := by
  exact comparison_signed x y z (.inl hz)

assert_kernel_only quartic_signed
assert_kernel_only comparison_signed
assert_kernel_only comparison

private theorem radical_lt (x z b : ℝ) (hb : 0 < b)
    (sq : 9*x^2 - 10*x*z + 5*z^2 < b^2) : radical x z < b := by
  by_contra! n
  nlinarith only [square x z,sq,mul_nonneg (sub_nonneg.mpr n)
    (show 0 ≤ radical x z + b by linarith)]

/-- When z < 0 and x > z, three trial vectors with last coordinate
zero cover the whole interval. Each comparison is independent of y. -/
theorem negative (x y z : ℝ) (hz : z < 0) (hx : z < x) :
    low x y z 1 < printed x y z := by
  unfold printed
  by_cases ha : x < z/2
  · have r := radical_lt x z (-x-z) (by linarith) (by
      nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < z-2*x by linarith)])
    have nz : (![2,-1,2,0] : Fin 4 → ℝ) ≠ 0 := by
      intro h
      have con := congrFun h 0
      norm_num at con
    obtain ⟨E,m,b⟩ := bound7 x y z _ nz
    apply lt_of_le_of_lt ((bottom_isLeast (matrices x y z) 1).2 ⟨7,rfl,m⟩)
    norm_num [Fin.sum_univ_succ,weights,action7,cx,cy,cz] at b
    linarith only [r,b]
  by_cases hb : -z/2 < x
  · have r := radical_lt x z (3*x-2*z) (by linarith) (by
      nlinarith only [mul_pos (neg_pos.mpr hz) (show 0 < 2*x+z by linarith)])
    have nz : (![0,0,1,0] : Fin 4 → ℝ) ≠ 0 := by
      intro h
      exact one_ne_zero (α := ℝ) (congrFun h 2)
    obtain ⟨E,m,b⟩ := bound7 x y z _ nz
    apply lt_of_le_of_lt ((bottom_isLeast (matrices x y z) 1).2 ⟨7,rfl,m⟩)
    norm_num [Fin.sum_univ_succ,weights,action7,cx,cy,cz] at b
    linarith only [r,b]
  have r := radical_lt x z (31*x/15-3*z) (by linarith) (by
    have u : 0 ≤ 2*x-z := by linarith
    have v : 0 ≤ -z-2*x := by linarith
    nlinarith only [mul_nonneg u v,mul_nonneg u (neg_nonneg.mpr hz.le),
      sq_pos_of_ne_zero hz.ne])
  have nz : (![1,-2,7,0] : Fin 4 → ℝ) ≠ 0 := by
    intro h
    have con := congrFun h 0
    norm_num at con
  obtain ⟨E,m,b⟩ := bound7 x y z _ nz
  apply lt_of_le_of_lt ((bottom_isLeast (matrices x y z) 1).2 ⟨7,rfl,m⟩)
  norm_num [Fin.sum_univ_succ,weights,action7,cx,cy,cz] at b
  linarith only [r,b]

private theorem radical_zero (x : ℝ) : radical x 0 = |3*x| := by
  unfold radical
  rw [show 9*x^2-10*x*0+5*(0:ℝ)^2=(3*x)^2 by ring,Real.sqrt_sq_eq_abs]

/-- At zero inter-triangle exchange, the proposed energy is always
a quartic root. A second level can still undercut it. -/
theorem zero (x y : ℝ) :
    low x y 0 1 = min (printed x y 0) (-3*y/2) := by
  rw [(decoupled_intercepts x y).2.1]
  have e : printed x y 0 = 2*min (quartet x y) (-x+y/4) := by
    unfold printed
    rw [radical_zero]
    unfold quartet
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos (by linarith),min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith),min_eq_right (by linarith)]
      ring
  rw [e,triangleMin,← min_assoc]
  generalize min (quartet x y) (-x + y/4) = a
  rcases le_total a (-3*y/4) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith)]
  · rw [min_eq_right h,min_eq_right (by linarith)]
    ring

assert_kernel_only negative
assert_kernel_only zero

private theorem zero_under (x y : ℝ) :
    low x y 0 1 < printed x y 0 ↔ max x (-x/2) < y := by
  rw [zero,min_lt_iff]
  unfold printed
  rw [radical_zero]
  simp only [lt_self_iff_false,false_or]
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos (by linarith),max_eq_right (by linarith)]
    constructor <;> intro k <;> linarith
  · rw [abs_of_nonneg (by linarith),max_eq_left (by linarith)]
    constructor <;> intro k <;> linarith

/-- A piecewise-linear test for the error sign on all of real coupling
space, including both signs of each exchange and the coordinate planes.
Equality holds exactly when neither strict comparison holds. -/
theorem all_signed (x y z : ℝ) :
    (low x y z 1 < printed x y z ↔
      (if z = 0 then max x (-x/2) else x) < y ∨ (z < 0 ∧ z < x)) ∧
    (printed x y z < low x y z 1 ↔
      y < x ∧ x ≠ z ∧ (0 < z ∨ x < z ∧ z < 0)) := by
  rcases lt_trichotomy z 0 with hz|hz|hz
  · rcases lt_or_ge z x with hx|hx
    · have h := negative x y z hz hx
      simp [h,hz,hx,hz.ne,not_lt.mpr hx.le,not_lt.mpr hz.le,not_lt.mpr h.le]
    · obtain ⟨a,_,b⟩ := comparison_signed x y z (.inr ⟨hx,hz⟩)
      simp only [a,b,if_neg hz.ne,not_lt.mpr hx,not_lt.mpr hz.le,hz,and_false,or_false,
        false_or,and_true]
      exact ⟨trivial,⟨fun ⟨u,v⟩ => ⟨u,v,lt_of_le_of_ne hx v⟩,
        fun ⟨u,v,_⟩ => ⟨u,v⟩⟩⟩
  · subst z
    have h : low x y 0 1 ≤ printed x y 0 := by rw [zero]; exact min_le_left _ _
    simp [zero_under,not_lt.mpr h]
  · obtain ⟨a,_,b⟩ := comparison x y z hz
    simp [a,b,hz,hz.ne',not_lt.mpr hz.le]

assert_kernel_only all_signed

assert_kernel_only obstruction

end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Obstruction
