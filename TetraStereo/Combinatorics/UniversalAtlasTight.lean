import TetraStereo.Combinatorics.UniversalAtlasCast

/-!
# A three-row obstruction on the rational moment curve

Five labels suffice. The linear equation with normal
`(ab+bc+ca, -(a+b+c), 1)` and constant `abc` contains the sites
at parameters `a,b,c`. Its residual at `t` is `(t-a)(t-b)(t-c)`.
Reflecting one unqueried site across that plane fixes the three
requested rows but changes its distance to every other off-plane site.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Tight

open HexagonStrip
open scoped InnerProductSpace

abbrev Label := Fin 5
def t (i : Label) : ℚ := i.val

def D (i j : Label) : ℚ :=
  (t i - t j)^2 + (t i^2 - t j^2)^2 + (t i^3 - t j^3)^2

def u (a b c : Label) := t a*t b+t b*t c+t c*t a
def v (a b c : Label) := -(t a + t b + t c)
def w (a b c : Label) := u a b c ^ 2 + v a b c ^ 2 + 1
def f (a b c i : Label) := (t i - t a)*(t i - t b)*(t i - t c)

def correction (a b c i j : Label) : ℚ :=
  4 * f a b c i * f a b c j / w a b c

def split (a b c x i j : Label) : ℚ :=
  if i = x then
    if j = x then D i j else D i j + correction a b c x j
  else if j = x then D i j + correction a b c x i else D i j

theorem positive (a b c : Label) : 0 < w a b c :=
  add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) one_pos

private def intD (i j : Label) : ℤ :=
  let x := (i.val : ℤ)
  let y := (j.val : ℤ)
  (x-y)^2 + (x^2-y^2)^2 + (x^3-y^3)^2

private theorem distinct : ∀ a i j : Label, intD a i = intD a j → i = j := by decide

theorem profile (a i j : Label) (eq : D a i = D a j) : i = j := by
  apply distinct a
  apply Int.cast_injective (α := ℚ)
  simpa [intD,D,t] using eq

noncomputable section

def p (i : Label) : V := !₂[(t i:ℝ),(t i:ℝ)^2,(t i:ℝ)^3]
def normal (a b c : Label) : V := !₂[(u a b c:ℝ),(v a b c:ℝ),1]

theorem p_table (i j : Label) : ‖p i-p j‖^2 = liftQ D i j := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [liftQ,D,p,Fin.sum_univ_succ]
  ring

theorem pose : MetricPose (liftQ D) := by
  refine ⟨p,p_table,fun i j eq => profile 0 i j (Rat.cast_injective (α := ℝ) ?_)⟩
  change liftQ D 0 i = liftQ D 0 j
  rw [← p_table,← p_table,eq]

theorem length (a b c : Label) :
    ⟪normal a b c,normal a b c⟫_ℝ = w a b c := by
  rw [PiLp.inner_apply]
  simp [normal,w,Fin.sum_univ_succ]
  ring

theorem height (a b c i j : Label) :
    ⟪p i-p j,normal a b c⟫_ℝ = (f a b c i:ℝ) - f a b c j := by
  simp [PiLp.inner_apply,p,normal,Fin.sum_univ_succ,f,u,v]
  ring

def reflect (a b c x : Label) : V :=
  p x - (2*(f a b c x:ℝ) / (w a b c:ℝ)) • normal a b c

theorem reflected (a b c x j : Label) :
    ‖reflect a b c x - p j‖^2 = (D x j:ℝ) + correction a b c x j := by
  have h : (w a b c:ℝ) ≠ 0 := by exact_mod_cast (positive a b c).ne'
  rw [reflect,sub_right_comm,norm_sub_sq_real,p_table,real_inner_smul_right,height,
    ← real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_smul_right,length]
  simp only [liftQ,correction]
  push_cast
  field_simp
  ring

def moved (a b c x i : Label) : V := if i = x then reflect a b c x else p i

theorem split_table (a b c x i j : Label) :
    ‖moved a b c x i - moved a b c x j‖^2 = liftQ (split a b c x) i j := by
  by_cases hi : i = x <;> by_cases hj : j = x
  · subst i j
    simp [liftQ,split,D]
  · subst i
    simp [moved,hj,liftQ,split,reflected]
  · subst j
    have r : D x i = D i x := by unfold D; ring
    rw [moved,moved,if_neg hi,if_pos rfl,norm_sub_rev,reflected,r]
    simp [liftQ,split,hi]
  · simpa [moved,hi,hj,liftQ,split] using p_table i j

end
end TetraStereo.Combinatorics.UniversalStereo.Atlas.Tight
