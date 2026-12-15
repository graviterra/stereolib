import TetraStereo.Combinatorics.HexagonHydrogenModel

/-!
# Exact real interpretation of integer coordinates

A triple stores the coefficients of a,b,c in thirds. The polynomial
`form` is 27 times the scalar product in this chart. The origin and
the actual three-dimensional tetrahedral frame remain arbitrary.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

abbrev Code := ℤ × ℤ × ℤ

def form (x y : Code) : ℤ :=
  4 * (x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2) -
  (x.1+x.2.1+x.2.2)*(y.1+y.2.1+y.2.2)

def sq (x : Code) := form x x

def vec (a b c : V) (x : Code) :=
  (1/3 : ℝ) • ((x.1:ℝ) • a + (x.2.1:ℝ) • b + (x.2.2:ℝ) • c)

def point (O a b c : V) (x : Code) := O + vec a b c x

def pmPoint (O a b c : V) (x : Code) := O + (1/154:ℝ) • vec a b c x

def mix (p r : Code) (k : ℤ) : Code :=
  ((154-k)*p.1 + k*r.1, (154-k)*p.2.1 + k*r.2.1, (154-k)*p.2.2 + k*r.2.2)

def closeSq (p q r s : Code) (k l : ℤ) := sq (mix p r k - mix q s l)

/-- Test that x,y and the candidate location r are the ends of three
unit rays at p with the tetrahedral scalar products. -/
abbrev Slot (p x y r : Code) : Prop :=
  sq (x-p) = 27 ∧ sq (y-p) = 27 ∧ sq (r-p) = 27 ∧
  form (x-p) (y-p) = -9 ∧ form (x-p) (r-p) = -9 ∧ form (y-p) (r-p) = -9

variable {O a b c : V}

theorem vec_sub (a b c : V) (x y : Code) :
    vec a b c (x-y) = vec a b c x - vec a b c y := by
  simp only [vec, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  module

theorem point_sub (O a b c : V) (x y : Code) :
    point O a b c x - point O a b c y = vec a b c (x-y) := by
  rw [vec_sub]
  unfold point
  module

theorem inner_vec (T : Tetra a b c) (x y : Code) :
    ⟪vec a b c x, vec a b c y⟫_ℝ = (form x y : ℝ)/27 := by
  simp only [vec, form, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    real_inner_smul_left, real_inner_smul_right, inner_add_right, inner_add_left,
    real_inner_self_eq_norm_sq, real_inner_comm a b, real_inner_comm a c, real_inner_comm b c,
    T.aa,T.bb,T.cc,T.ab,T.ac,T.bc]
  ring

theorem sq_vec (T : Tetra a b c) (x : Code) :
    ‖vec a b c x‖^2 = (sq x : ℝ)/27 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec T, sq]

theorem sq_point (T : Tetra a b c) (O : V) (x y : Code) :
    ‖point O a b c x - point O a b c y‖^2 = (sq (x-y) : ℝ)/27 := by
  rw [point_sub, sq_vec T]

theorem distinct_points (T : Tetra a b c) (O : V) {x y : Code} (he : sq (x-y) ≠ 0) :
    point O a b c x ≠ point O a b c y := by
  intro h
  have e := sq_point T O x y
  rw [h,sub_self,norm_zero] at e
  have ez : (sq (x-y) : ℝ) = 0 := by linarith only [e]
  exact he (by exact_mod_cast ez)

theorem gap_pm (T : Tetra a b c) (O : V) (x y : Code) :
    gap (pmPoint O a b c x) (pmPoint O a b c y) = (sq (x-y) : ℝ)/27 := by
  unfold gap pmPoint
  rw [show (154:ℝ) • ((O + (1/154:ℝ) • vec a b c x) -
      (O + (1/154:ℝ) • vec a b c y)) = vec a b c (x-y) by rw [vec_sub]; module]
  exact sq_vec T _

theorem mix_vec (a b c : V) (x r : Code) (k : ℤ) :
    vec a b c (mix x r k) = (154-(k:ℝ)) • vec a b c x + (k:ℝ) • vec a b c r := by
  unfold vec mix
  push_cast
  module

theorem carbon_pm (O a b c : V) (x r : Code) :
    pmPoint O a b c (mix x r 154) = point O a b c r := by
  rw [pmPoint, mix_vec, point]
  push_cast
  module

theorem hydrogen_pm (O a b c : V) (x r : Code) :
    pmPoint O a b c (mix x r 109) =
    tip (point O a b c x) (point O a b c r - point O a b c x) := by
  rw [pmPoint, mix_vec, tip]
  unfold point
  push_cast
  module

theorem slot_frame (T : Tetra a b c) (O : V) {p x y r : Code} (h : Slot p x y r) :
    Tetra (point O a b c x - point O a b c p)
      (point O a b c y - point O a b c p)
      (point O a b c r - point O a b c p) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  constructor <;> simp only [point_sub, sq_vec T, inner_vec T, h₁,h₂,h₃,h₄,h₅,h₆] <;>
    norm_num

assert_kernel_only inner_vec
assert_kernel_only sq_point
assert_kernel_only distinct_points
assert_kernel_only gap_pm
assert_kernel_only carbon_pm
assert_kernel_only hydrogen_pm
assert_kernel_only slot_frame

end
end TetraStereo.Combinatorics.HexagonHydrogen
