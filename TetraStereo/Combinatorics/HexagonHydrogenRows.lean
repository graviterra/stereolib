import TetraStereo.Combinatorics.HexagonHydrogenForce

/-!
# Coordinates and contact rows for the two-edge overlap

The two additional arms of a boat are indexed by U and I. The I label
stands for the manuscript's V site, avoiding the name of the vector
space. Suffix f denotes a chair and t a boat. The integer chart keeps
all positions exact, including the two nonbonded test sites P and J in
the double boat case.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

namespace K

def X : Code := (0,0,0)
def A : Code := (3,0,0)
def B : Code := (0,3,0)
def U : Code := (3,0,-3)
def I : Code := (0,3,-3)
def W : Code := (6,3,3)
def Y : Code := (3,6,3)
def Cf : Code := (3,3,-3)
def Ct : Code := (0,0,-5)
def Df : Code := (6,6,3)
def Dt : Code := (5,5,5)
def M : Code := (-3,-3,-3)
def N : Code := (-3,-3,-6)
def E : Code := (0,0,3)
def F : Code := (3,3,6)
def R : Code := (6,6,0)
def P : Code := (6,3,-2)
def Q : Code := (3,6,-2)
def K₁ : Code := (9,3,3)
def L : Code := (9,3,0)
def S : Code := (3,9,3)
def T : Code := (3,9,0)
def J : Code := (8,5,2)

def first (i : Bool) := if i then Ct else Cf
def second (j : Bool) := if j then Dt else Df

end K

theorem ptX (O a b c : V) : point O a b c K.X = O := by
  norm_num [point,vec,K.X]

theorem ptA (O a b c : V) : point O a b c K.A = O+a := by
  norm_num [point,vec,K.A]
  module

theorem ptB (O a b c : V) : point O a b c K.B = O+b := by
  norm_num [point,vec,K.B]
  module

theorem ptU (O a b c : V) : point O a b c K.U = O+(a-c) := by
  norm_num [point,vec,K.U]
  module

theorem ptI (O a b c : V) : point O a b c K.I = O+(b-c) := by
  norm_num [point,vec,K.I]
  module

theorem ptW (O a b c : V) : point O a b c K.W = O+(a-fourth a b c) := by
  norm_num [point,vec,K.W,fourth]
  module

theorem ptY (O a b c : V) : point O a b c K.Y = O+(b-fourth a b c) := by
  norm_num [point,vec,K.Y,fourth]
  module

theorem ptCf (O a b c : V) : point O a b c K.Cf = O+distal a b c false := by
  norm_num [point,vec,K.Cf,distal]
  module

theorem ptCt (O a b c : V) : point O a b c K.Ct = O+distal a b c true := by
  norm_num [point,vec,K.Ct,distal]
  module

theorem ptDf (O a b c : V) : point O a b c K.Df = O+distal a b (fourth a b c) false := by
  norm_num [point,vec,K.Df,fourth,distal]
  module

theorem ptDt (O a b c : V) : point O a b c K.Dt = O+distal a b (fourth a b c) true := by
  norm_num [point,vec,K.Dt,fourth,distal]
  module

theorem ptM (O a b c : V) : point O a b c K.M = O+fourth a b c := by
  norm_num [point,vec,K.M,fourth]
  module

theorem ptN (O a b c : V) : point O a b c K.N = O+(fourth a b c-c) := by
  norm_num [point,vec,K.N,fourth]
  module

theorem ptFirst (O a b c : V) (i : Bool) :
    point O a b c (K.first i) = O+distal a b c i := by
  cases i
  · exact ptCf ..
  · exact ptCt ..

theorem ptSecond (O a b c : V) (j : Bool) :
    point O a b c (K.second j) = O+distal a b (fourth a b c) j := by
  cases j
  · exact ptDf ..
  · exact ptDt ..

variable {C : V → Prop} {H : V → V → Prop} {O a b c : V}

abbrev Has (C : V → Prop) (O a b c : V) (p : Code) := C (point O a b c p)

structure Core (C : V → Prop) (O a b c : V) (i j : Bool) : Prop where
  X : Has C O a b c K.X
  A : Has C O a b c K.A
  B : Has C O a b c K.B
  U : Has C O a b c K.U
  C₁ : Has C O a b c (K.first i)
  I : Has C O a b c K.I
  W : Has C O a b c K.W
  D : Has C O a b c (K.second j)
  Y : Has C O a b c K.Y

theorem Pair.core {i j : Bool} (p : Pair C O a b c i j) :
    Core C O a b c i j := by
  constructor <;> unfold Has
  · rw [ptX]; exact p.X
  · rw [ptA]; exact p.A
  · rw [ptB]; exact p.B
  · rw [ptU]; exact p.U
  · rw [ptFirst]; exact p.C₁
  · rw [ptI]; exact p.V₁
  · rw [ptW]; exact p.W
  · rw [ptSecond]; exact p.D
  · rw [ptY]; exact p.Y

theorem Pair.flip {i j : Bool} (p : Pair C O a b c i j) :
    Pair C O a b (fourth a b c) j i := by
  refine ⟨p.X, p.A, p.B, p.W, p.D, p.Y, ?_, ?_, ?_⟩ <;>
    rw [fourth_involutive]
  · exact p.U
  · exact p.C₁
  · exact p.V₁

/-- Each row records the two rays, both hydrogen contacts, and the
remaining carbon separation. All squared lengths here are multiplied by 27. -/
abbrev Row (p x y r q z w s : Code) (h m g : ℤ) : Prop :=
  Slot p x y r ∧ Slot q z w s ∧ Contact p q r s h m ∧ 23716 * sq (r-s) = g

theorem row_flag :
    Row K.X K.A K.B K.M K.Ct K.U K.I K.N
      914112 819747 640332 := by decide +kernel

theorem row_chairs :
    Row K.Cf K.U K.I K.R K.Df K.W K.Y K.R
      145800 54675 0 := by decide +kernel

theorem row_double :
    Row K.U K.A K.Ct K.P K.W K.A K.Dt K.J
      996872 924467 758912 := by decide +kernel

theorem row_left :
    Row K.U K.A K.Ct K.P K.Df K.W K.Y K.R
      962712 819747 640332 := by decide +kernel

theorem row_right :
    Row K.I K.B K.Ct K.Q K.Df K.W K.Y K.R
      962712 819747 640332 := by decide +kernel

theorem row_third :
    Row K.W K.A K.Df K.K₁ K.P K.U K.R K.L
      914112 819747 640332 := by decide +kernel

theorem row_fourth :
    Row K.Y K.B K.Df K.S K.Q K.I K.R K.T
      914112 819747 640332 := by decide +kernel

theorem row_force {cc ch hh : ℝ} (T : Tetra a b c) (G : Screen C H cc ch hh)
    {p x y r q z w s : Code} {h m g : ℤ} (row : Row p x y r q z w s h m g)
    (hp : Has C O a b c p) (hx : Has C O a b c x) (hy : Has C O a b c y)
    (hq : Has C O a b c q) (hz : Has C O a b c z) (hw : Has C O a b c w)
    (hh' : (h:ℝ)/27 ≤ hh) (hm : (m:ℝ)/27 ≤ ch) :
    Has C O a b c r ∧ Has C O a b c s :=
  contact_force T G hp hx hy hq hz hw row.1 row.2.1 row.2.2.1 hh' hm

assert_kernel_only Pair.core
assert_kernel_only Pair.flip
assert_kernel_only row_flag
assert_kernel_only row_chairs
assert_kernel_only row_double
assert_kernel_only row_left
assert_kernel_only row_right
assert_kernel_only row_third
assert_kernel_only row_fourth
assert_kernel_only row_force

end
end TetraStereo.Combinatorics.HexagonHydrogen
