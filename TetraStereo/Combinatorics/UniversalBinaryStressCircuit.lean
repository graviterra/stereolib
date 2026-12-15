import TetraStereo.Combinatorics.UniversalBinaryStressRational
import TetraStereo.Combinatorics.UniversalBinaryEval

/-!
# Seven-input Boolean verification of a displacement certificate

Four measurements enter the circuit with three proposed multipliers.
The syntax and all constants are fixed. Word lengths are public and
positive denominators are a precondition. This cost covers verification
of the proposed values, excluding their discovery and the extraction
of squared lengths or inner products from coordinates.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
open HexagonStrip HexagonCage.Runtime
open scoped InnerProductSpace

inductive Pin where
  | xx | yy | xy | rr | a | b | c
  deriving DecidableEq, Repr

def test : Formula Pin :=
  let a := Expr.var Pin.a
  let b := Expr.var Pin.b
  let c := Expr.var Pin.c
  let d := (((Expr.rat 4).mul (a.sub (.rat 1))).mul b).mul c
  let d := ((d.sub a).sub b).sub c
  let w := (d.mul ((a.add b).add c)).mul (.var .rr)
  let p := (b.mul (a.add c)).mul (.var .xx)
  let q := (c.mul (a.add b)).mul (.var .yy)
  let z := (((((Expr.rat 4).mul a).sub (.rat 2)).mul b).mul c).mul (.var .xy)
  .and (.lt (.rat 1) a) (.and (.lt (.rat 0) b) (.and (.lt (.rat 0) c)
    (.and (.lt (.rat 0) d) (.lt (((w.add p).add q).add z) (.rat 0)))))

def circuit (ρ : Pin → Fraction) : Meter Bool := Binary.check ρ test

theorem test_size : Work.formulaNodes test = 83 := by decide

theorem test_literals : Binary.literals test = 3 := by decide

theorem circuit_iff (ρ : Pin → Fraction) (h : ∀ i, (ρ i).Valid) :
    (circuit ρ).out = true ↔ verify (ρ .xx).read (ρ .yy).read (ρ .xy).read
      (ρ .rr).read (ρ .a).read (ρ .b).read (ρ .c).read = true := by
  rw [circuit,Binary.check_eq ρ h]
  simp only [test,Formula.check,Expr.evalQ,verify,Bool.and_eq_true,decide_eq_true_eq]

theorem circuit_steps (ρ : Pin → Fraction) (B : ℕ) (h : ∀ i, (ρ i).width ≤ B) :
    (circuit ρ).steps ≤ 2000*((max B 3+2)*83)^2 := by
  have w := weight_le ρ test B h
  rw [test_size,test_literals] at w
  exact (Binary.check_steps ρ test).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _))

def inputs (xx yy xy rr a b c : ℚ) : Pin → Fraction
  | .xx => Fraction.encode xx
  | .yy => Fraction.encode yy
  | .xy => Fraction.encode xy
  | .rr => Fraction.encode rr
  | .a => Fraction.encode a
  | .b => Fraction.encode b
  | .c => Fraction.encode c

theorem circuit_iff_verify (xx yy xy rr a b c : ℚ) :
    (circuit (inputs xx yy xy rr a b c)).out = true ↔ verify xx yy xy rr a b c = true := by
  have h (i : Pin) : (inputs xx yy xy rr a b c i).Valid := by
    cases i <;> exact (Fraction.encode_spec _).1
  rw [circuit_iff _ h]
  simp only [inputs,(Fraction.encode_spec _).2]

theorem stable_iff_circuit {u v : V} {r : ℝ} {xx yy xy rr : ℚ}
    (h : 0 ≤ r) (hu : ‖u‖^2 = (xx:ℝ)) (hv : ‖v‖^2 = (yy:ℝ))
    (hxy : ⟪u,v⟫_ℝ = (xy:ℝ)) (hr : r^2 = (rr:ℝ)) :
    Stable u v r ↔ ∃ a b c, (circuit (inputs xx yy xy rr a b c)).out = true := by
  simp only [circuit_iff_verify,stable_iff_verify h hu hv hxy hr]

assert_kernel_only test_size
assert_kernel_only test_literals
assert_kernel_only circuit_iff
assert_kernel_only circuit_steps
assert_kernel_only circuit_iff_verify
assert_kernel_only stable_iff_circuit

end TetraStereo.Combinatorics.Universal.Binary.Stress

namespace TetraStereo.Combinatorics.Universal.Binary
#guard Stress.verify 1 13 (-3) (9/64) 5 5 1
#guard !(Stress.verify 1 13 (-3) (9/64) 2 1 1)
#guard (Stress.circuit (Stress.inputs 1 13 (-3) (9/64) 5 5 1)).out
#guard !(Stress.circuit (Stress.inputs 1 13 (-3) (9/64) 2 1 1)).out
end TetraStereo.Combinatorics.Universal.Binary
