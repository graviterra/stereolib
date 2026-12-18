import TetraStereo.Combinatorics.UniversalMolClarSixCurveRecovery

/-! # Physical product readings and confinement of arbitrary pure competitors
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Quantum Inertia Matching Support
variable {I : Type*} {R : Sites I → Dial}

theorem product_basis (R : Sites I → Dial) (z : ℂ) : Product.Basis (basis R z) :=
  ⟨basis_local R z,basis_orthogonal R z⟩

theorem real_product_basis (R : Sites I → Dial) (x : ℝ) (u : Bits I) :
    Product.IsReal (basis R x u) := basis_real R x u

variable [Fintype I] [DecidableEq I] {f g : Bits I → ℂ}

theorem read_product (f : Bits I → ℂ) (W : Product.Row (Sites I)) :
    Six.probe (Product.effect W) (gram (vector f)) =
      Complex.normSq (response (Sites I) f W) := by
  change Menu.readout (Menu.flattened W) (gram (vector f)) = _
  rw [Menu.readout_score,Menu.score,response_at]
  apply congrArg Complex.normSq
  exact sum_congr (by ext; simp) fun _ _ => rfl

theorem probe_product (f : Bits I → ℂ) (R : Sites I → Dial) (z : ℂ) :
    Six.probe (Product.effect (initial R z)) (gram (vector f)) = probability R z f :=
  read_product f _

theorem real_data (h : Six.Products (vector f) (vector g))
    {W : Product.Row (Sites I)} (m : Product.IsReal W) :
    Complex.normSq (response (Sites I) f W) = Complex.normSq (response (Sites I) g W) := by
  rw [←read_product,←read_product,Physical.effect_tens]
  apply congrArg Complex.re (h _ ?_)
  intro i
  simp only [Quantum.Sym,Physical.projector,m i false,m i true,mul_comm]

theorem have_base (h : Six.Products (vector f) (vector g)) (j : ℕ) :
    probability R (base j) f = probability R (base j) g :=
  real_data h (real_product_basis R (point j) (fun _ => false))

theorem have_z (h : Six.Products (vector f) (vector g)) : SameZ (vector f) (vector g) := by
  apply labelled_z.mpr
  intro x
  rw [←response_delta f x,←response_delta g x]
  exact real_data h (by intro i b; simp [delta])

theorem x_at (f : Bits I → ℂ) (x : Bits I) :
    inX f x = response (Sites I) f (fun i b => xGate b (x i)) := by
  exact sum_congr (by ext; simp) fun _ _ => mul_comm ..

theorem have_x (h : Six.Products (vector f) (vector g)) : SameX (vector f) (vector g) := by
  apply labelled_x.mpr
  intro x
  rw [x_at,x_at]
  apply real_data h
  intro i b
  cases b <;> cases e : x i <;> simp [xGate,rot,e]

assert_kernel_only product_basis
assert_kernel_only probe_product
assert_kernel_only have_base
assert_kernel_only have_z
assert_kernel_only have_x
end
end TetraStereo.Clar.Six.Curve
