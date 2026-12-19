import TetraStereo.Combinatorics.UniversalMolJointGraph
import TetraStereo.Combinatorics.UniversalMolJointInverse
import TetraStereo.Combinatorics.UniversalMolJointPick

/-!
# Pair compression by implicit differentiation

Only the point on the graph is encoded. The tangent reconstructs
the slope, hence the intercept, by rational polynomial operations.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell

abbrev Scalar := Expr Unit

def freeze (b : ℕ) (e : Plane) : Scalar :=
  (Join.substE (fixed b) e).rename fun _ => ()

theorem freeze_eval (b : ℕ) (e : Plane) (t : ℝ) :
    (freeze b e).eval (fun _ => t) = e.eval ![(b:ℝ),t] := by
  rw [freeze,Expr.eval_rename,Join.eval_substE]
  apply congrArg (fun ρ => e.eval ρ)
  funext i
  fin_cases i <;> simp [fixed]

structure Fork where
  code : RootCode
  left : Scalar
  right : Scalar

def Fork.Reads (m : Fork) (x y t : ℝ) :=
  Represents m.code t ∧ m.left.eval (fun _ => t) = x ∧ m.right.eval (fun _ => t) = y

def back (c : RootCode) (b : ℕ) (u w : Scalar) : Fork :=
  let q := -u * w
  ⟨c, .var () - Expr.rat b * q, q⟩

def splitAt (f : Formula (Fin 2)) (p : Probe) : Fork :=
  let c := pinAt f p.2
  let u := freeze p.2 (diffAt 0 p.1)
  let v := freeze p.2 (diffAt 1 p.1)
  back c p.2 u (inverse c v)

theorem splitAt_spec {f : Formula (Fin 2)} {x y : ℝ}
    (hf : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) {p : Probe} (hp : good f p = true) :
    (splitAt f p).Reads x y (x+(p.2:ℝ)*y) := by
  obtain ⟨h,nz⟩ := (good_iff hf _).mp hp
  have ht := pinAt_spec hf p.2
  have g := tangent p.1 x y h p.2
  have slope : -(diffAt 0 p.1).eval ![(p.2:ℝ),x+(p.2:ℝ)*y] *
      ((diffAt 1 p.1).eval ![(p.2:ℝ),x+(p.2:ℝ)*y])⁻¹ = y := by
    rw [eq_neg_of_add_eq_zero_left g, neg_neg, mul_comm _ y, mul_assoc, mul_inv_cancel₀ nz, mul_one]
  refine ⟨ht,?_⟩
  simp only [splitAt,back,Expr.eval_sub,Expr.eval_mul,Expr.eval_neg,inverse_eval ht,freeze_eval,
    slope]
  simp

def merge (c d : RootCode) : Fork :=
  let f := graph c d
  splitAt f (pick f)

theorem merge_spec {c d : RootCode} {x y : ℝ}
    (hx : Represents c x) (hy : Represents d y) :
    (merge c d).Reads x y (x+((pick (graph c d)).2:ℝ)*y) :=
  splitAt_spec (graph_iff hx hy) (pick_spec (graph_iff hx hy))

assert_kernel_only freeze_eval
assert_kernel_only splitAt_spec
assert_kernel_only merge_spec
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
