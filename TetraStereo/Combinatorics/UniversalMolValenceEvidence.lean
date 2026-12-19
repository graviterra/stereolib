import TetraStereo.Combinatorics.UniversalMolValenceMatch
import TetraStereo.Combinatorics.UniversalMolJointPose
import TetraStereo.Combinatorics.UniversalChoiceSlice
import TetraStereo.Combinatorics.UniversalQuantified

/-!
# Measurements with shared electronic and geometric variables

A formula can relate a localized bond increment to a length, or impose
a correlation among several signed volumes. All occurrences see the
same electronic allocation and the same placement. Quantifiers over
real numbers are eliminated before substituting the readings. Thus a
bound name never captures a coordinate used inside an expression.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence
open OneCenter HexagonStrip
open MolQuery (Cert expanded PointMap Rows)
open Universal Universal.Cell
open Intrinsic.Joint.Line.Pose (Feature feature values feature_eval)
variable {n : ℕ}

inductive Gauge (n : ℕ) where
  | shape (j : Feature n)
  | lone (i : Fin n)
  | promoted (i j : Fin n)
  deriving DecidableEq

def selected (ds : List RawBond) (i j : Fin n) : Bool :=
  ds.any fun e => e.connects i j

noncomputable def reading (ds : List RawBond) (ls : Fin n → ℕ) (p : Fin n → V) :
    Gauge n → ℝ
  | .shape j => values p j
  | .lone i => ls i
  | .promoted i j => if selected ds i j then 1 else 0

def sensor (ds : List RawBond) (ls : Fin n → ℕ) : Gauge n → Expr (Coord (Fin n))
  | .shape j => feature j
  | .lone i => .rat (ls i)
  | .promoted i j => if selected ds i j then 1 else 0

theorem sensor_eval (ds : List RawBond) (ls : Fin n → ℕ) (ρ : Coord (Fin n) → ℝ) :
    (fun i => (sensor ds ls i).eval ρ) = reading ds ls (decode ρ) := by
  funext i
  cases i with
  | shape j => exact feature_eval ρ j
  | lone j => simp [reading,sensor]
  | promoted i j => cases h : selected ds i j <;> simp [reading,sensor,h]

variable {α β : Type}

def wireE (w : α → Expr β) : Expr α → Expr β
  | .var i => w i
  | .rat q => .rat q
  | .add a b => .add (wireE w a) (wireE w b)
  | .sub a b => .sub (wireE w a) (wireE w b)
  | .mul a b => .mul (wireE w a) (wireE w b)

def wire (w : α → Expr β) : Formula α → Formula β
  | .top => .top
  | .bot => .bot
  | .lt a b => .lt (wireE w a) (wireE w b)
  | .le a b => .le (wireE w a) (wireE w b)
  | .eq a b => .eq (wireE w a) (wireE w b)
  | .and a b => .and (wire w a) (wire w b)
  | .or a b => .or (wire w a) (wire w b)
  | .not a => .not (wire w a)

theorem wireE_eval (w : α → Expr β) (e : Expr α) (ρ : β → ℝ) :
    (wireE w e).eval ρ = e.eval (fun i => (w i).eval ρ) := by
  induction e <;> simp_all [wireE,Expr.eval]

theorem wire_iff (w : α → Expr β) (f : Formula α) (ρ : β → ℝ) :
    (wire w f).Holds ρ ↔ f.Holds (fun i => (w i).eval ρ) := by
  induction f <;> simp_all [wire,Formula.Holds,wireE_eval]

structure Evidence (n : ℕ) where
  law : Quantified (Gauge n) := .atom .top
  pins : List (Gauge n × RootCode) := []

def Evidence.Matches (e : Evidence n) (ds : List RawBond) (ls : Fin n → ℕ) (p : Fin n → V) :=
  e.law.Holds (reading ds ls p) ∧
    ∀ a ∈ e.pins, Represents a.2 (reading ds ls p a.1)

def Evidence.test (e : Evidence n) (ds : List RawBond) (ls : Fin n → ℕ) :=
  (wire (sensor ds ls) e.law.compile).and (wire (sensor ds ls) (Choice.bindings e.pins))

theorem Evidence.test_iff (e : Evidence n) (ds : List RawBond) (ls : Fin n → ℕ)
    (ρ : Coord (Fin n) → ℝ) :
    (e.test ds ls).Holds ρ ↔ e.Matches ds ls (decode ρ) := by
  simp only [test,Formula.Holds,wire_iff,sensor_eval,Quantified.compile_iff,Matches]
  rw [Choice.bindings_iff]
  rfl

assert_kernel_only sensor_eval
assert_kernel_only wireE_eval
assert_kernel_only wire_iff
assert_kernel_only Evidence.test_iff

end TetraStereo.Combinatorics.UniversalStereo.Valence
