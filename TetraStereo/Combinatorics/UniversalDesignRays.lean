import TetraStereo.Combinatorics.UniversalStereo

/-!
# Real arithmetic with right angles and a common origin

All equations are in the oriented Cartesian frame. A ray has a
strictly positive scale, fixed uniquely by its assigned radius.
No slope or arithmetic signal is assumed nonzero.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Design.Rays
open HexagonStrip
open scoped InnerProductSpace

def d (a b c : ℝ) : V := !₂[a,b,c]
def dir (p u : V) := ∃ a : ℝ, 0 < a ∧ p = a • u
def ortho (p q : V) := ⟪p,q⟫_ℝ = 0

variable {p q u v : V}

theorem self (p : V) : dir p p := ⟨1,one_pos,(one_smul ℝ p).symm⟩

theorem radius {r : ℝ} (hr : 0 < r) (h : u ≠ 0) :
    ∃! p, dir p u ∧ ‖p‖ = r := by
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr h
  have pos := div_pos hr hu
  refine ⟨(r/‖u‖) • u,⟨⟨_,pos,rfl⟩,?_⟩,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,div_mul_cancel₀ _ hu.ne']
  · rintro _ ⟨⟨a,ha,rfl⟩,e⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha] at e
    rw [(eq_div_iff hu.ne').mpr e]

theorem ortho_right (h : dir q v) : ortho p q ↔ ortho p v := by
  obtain ⟨a,ha,rfl⟩ := h
  simp [ortho,real_inner_smul_right,ha.ne']

theorem ortho_pair (h : dir p u) (g : dir q v) : ortho p q ↔ ortho u v := by
  rw [ortho_right g]
  obtain ⟨a,ha,rfl⟩ := h
  simp [ortho,real_inner_smul_left,ha.ne']

theorem eq_zero (p : V) (x y z : ℝ) :
    ortho p (d x y z) ↔ p 0*x + p 1*y + p 2*z = 0 := by
  simp [ortho,d,PiLp.inner_apply,Fin.sum_univ_succ]
  constructor <;> intro h <;> linarith

theorem coords (p : V) (x y z : ℝ) :
    dir p (d x y z) ↔ ∃ a : ℝ, 0 < a ∧ p 0 = a*x ∧ p 1 = a*y ∧ p 2 = a*z := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,rfl,rfl,rfl⟩
  rintro ⟨a,ha,h0,h1,h2⟩
  refine ⟨a,ha,?_⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

def X (t : ℝ) := d t 1 0
def L (t : ℝ) := d 1 (-t) 0
def N (t : ℝ) := d t 1 t
def M (t : ℝ) := d 0 (-t) 1
def D (t : ℝ) := d t 1 1
def P (t : ℝ) := d 1 0 (-t)
def H (t : ℝ) := d 0 1 t

theorem signal : 0 < p 1 ∧ ortho p (d 0 0 3) ↔ ∃! t, dir p (X t) := by
  simp only [eq_zero,X,coords]
  constructor
  · rintro ⟨h,hz⟩
    refine ⟨p 0 / p 1,⟨p 1,h,mul_div_cancel₀ _ h.ne' |>.symm,by ring,by linarith⟩,?_⟩
    rintro t ⟨a,ha,x,y,_⟩
    rw [eq_div_iff h.ne']
    linear_combination -x + t*y
  rintro ⟨_,⟨a,ha,_,y,z⟩,_⟩
  constructor <;> linarith

def two (p : V) (i : Fin 3) (a b : V) := 0 < p i ∧ ortho p a ∧ ortho p b

theorem pair_change {a b : V} (i : Fin 3) (h : dir a u) (g : dir b v) :
    two p i a b ↔ two p i u v := by
  rw [two,two,ortho_right h,ortho_right g]

theorem left_iff (t : ℝ) : two p 0 (X t) (d 0 0 3) ↔ dir p (L t) := by
  simp only [two, X, L, eq_zero, coords]
  constructor
  · rintro ⟨hp,f,g⟩
    refine ⟨p 0,hp,?_,?_,?_⟩ <;> linarith
  rintro ⟨a,ha,u,v,w⟩
  rw [u,v,w]
  constructor <;> first | positivity | constructor <;> ring

theorem diag_iff (t : ℝ) : two p 1 (L t) (d 1 0 (-1)) ↔ dir p (N t) := by
  simp only [two, L, N, eq_zero, coords]
  constructor
  · rintro ⟨hp,f,g⟩
    refine ⟨p 1,hp,?_,?_,?_⟩ <;> linarith
  rintro ⟨a,ha,u,v,w⟩
  rw [u,v,w]
  constructor <;> first | positivity | constructor <;> ring

theorem middle_iff (t : ℝ) : two p 2 (d 1 0 0) (N t) ↔ dir p (M t) := by
  simp only [two, N, M, eq_zero, coords]
  constructor
  · rintro ⟨hp,f,g⟩
    refine ⟨p 2,hp,?_,?_,?_⟩ <;> linarith [congrArg (fun z => z*t) f]
  rintro ⟨a,ha,u,v,w⟩
  rw [u,v,w]
  constructor <;> first | positivity | constructor <;> ring

theorem lift_iff (t : ℝ) : two p 1 (L t) (d 0 1 (-1)) ↔ dir p (D t) := by
  simp only [two, L, D, eq_zero, coords]
  constructor
  · rintro ⟨hp,f,g⟩
    refine ⟨p 1,hp,?_,?_,?_⟩ <;> linarith
  rintro ⟨a,ha,u,v,w⟩
  rw [u,v,w]
  constructor <;> first | positivity | constructor <;> ring

theorem pole_iff (t : ℝ) : two p 0 (d 0 2 0) (D t) ↔ dir p (P t) := by
  simp only [two, D, P, eq_zero, coords]
  constructor
  · rintro ⟨hp,f,g⟩
    refine ⟨p 0,hp,?_,?_,?_⟩ <;> linarith
  rintro ⟨a,ha,u,v,w⟩
  rw [u,v,w]
  constructor <;> first | positivity | constructor <;> ring

theorem height_iff (t : ℝ) : two p 1 (d 1 0 0) (M t) ↔ dir p (H t) := by
  simp only [two, M, H, eq_zero, coords]
  constructor
  · rintro ⟨hp,f,g⟩
    refine ⟨p 1,hp,?_,?_,?_⟩ <;> linarith
  rintro ⟨a,ha,u,v,w⟩
  rw [u,v,w]
  constructor <;> first | positivity | constructor <;> ring

theorem sumPoint_iff (x y : ℝ) : two p 1 (L x) (M y) ↔ dir p (d x 1 y) := by
  simp only [two, L, M, eq_zero, coords]
  constructor
  · rintro ⟨hp,f,g⟩
    refine ⟨p 1,hp,?_,?_,?_⟩ <;> linarith
  rintro ⟨a,ha,u,v,w⟩
  rw [u,v,w]
  constructor <;> first | positivity | constructor <;> ring

theorem sumLine_iff (z : ℝ) : two p 0 (d 1 0 (-1)) (X z) ↔ dir p (d 1 (-z) 1) := by
  simp only [two, X, eq_zero, coords]
  constructor
  · rintro ⟨hp,f,g⟩
    refine ⟨p 0,hp,?_,?_,?_⟩ <;> linarith
  rintro ⟨a,ha,u,v,w⟩
  rw [u,v,w]
  constructor <;> first | positivity | constructor <;> ring

theorem productLine_iff (y z : ℝ) : two p 2 (P y) (H z) ↔ dir p (d y (-z) 1) := by
  simp only [two, P, H, eq_zero, coords]
  constructor
  · rintro ⟨hp,f,g⟩
    refine ⟨p 2,hp,?_,?_,?_⟩ <;> linarith
  rintro ⟨a,ha,u,v,w⟩
  rw [u,v,w]
  constructor <;> first | positivity | constructor <;> ring

theorem binaryLine_iff (t : ℝ) : two p 2 (P t) (d 0 1 1) ↔ dir p (d t (-1) 1) := by
  simp only [two, P, eq_zero, coords]
  constructor
  · rintro ⟨hp,f,g⟩
    refine ⟨p 2,hp,?_,?_,?_⟩ <;> linarith
  rintro ⟨a,ha,u,v,w⟩
  rw [u,v,w]
  constructor <;> first | positivity | constructor <;> ring


theorem addition {x y z : ℝ} (h : dir p (d x 1 y)) (g : dir q (d 1 (-z) 1)) :
    ortho p q ↔ x + y = z := by
  rw [ortho_pair h g,eq_zero]
  change x*1 + 1*(-z) + y*1 = 0 ↔ _
  constructor <;> intro hx <;> linarith

theorem multiplication {x y z : ℝ} (h : dir p (X x)) (g : dir q (d y (-z) 1)) :
    ortho p q ↔ x * y = z := by
  rw [ortho_pair h g,eq_zero]
  change x*y + 1*(-z) + 0*1 = 0 ↔ _
  constructor <;> intro hx <;> linarith

theorem binary {x : ℝ} (h : dir p (X x)) (g : dir q (d x (-1) 1)) :
    ortho p q ↔ x = 1 ∨ x = -1 := by
  rw [ortho_pair h g,eq_zero]
  change x*x + 1*(-1) + 0*1 = 0 ↔ _
  rw [← sub_eq_zero (a := x) (b := 1),← sub_eq_zero (a := x) (b := -1),
    ← mul_eq_zero]
  constructor <;> intro hx <;> linarith

assert_kernel_only radius
assert_kernel_only signal
assert_kernel_only pair_change
assert_kernel_only left_iff
assert_kernel_only diag_iff
assert_kernel_only middle_iff
assert_kernel_only lift_iff
assert_kernel_only pole_iff
assert_kernel_only height_iff
assert_kernel_only sumPoint_iff
assert_kernel_only sumLine_iff
assert_kernel_only productLine_iff
assert_kernel_only binaryLine_iff
assert_kernel_only addition
assert_kernel_only multiplication
assert_kernel_only binary
end TetraStereo.Combinatorics.Universal.Design.Rays
