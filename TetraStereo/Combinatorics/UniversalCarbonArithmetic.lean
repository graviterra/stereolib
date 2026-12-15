import TetraStereo.Combinatorics.UniversalSyntax
import TetraStereo.Combinatorics.UniversalCarbonSegment

/-!
# Compiling spatial predicates to polynomial syntax

The vector expressions need just three scalar coordinates. Segment
intersection is a finite disjunction over pairs of projected coordinates
and the two endpoints, with no existential witnesses for bond parameters.
-/

namespace TetraStereo.Combinatorics.UniversalCarbon

open HexagonStrip HexagonCage Universal
open scoped InnerProductSpace

variable {α : Type}

def plus (u v : Vec α) : Vec α := fun i => u i + v i
def minus (u v : Vec α) : Vec α := fun i => u i - v i
def scale (r : Expr α) (u : Vec α) : Vec α := fun i => r * u i
def vecEq (u v : Vec α) : Formula α :=
  Formula.all (List.finRange 3) fun i => .eq (u i) (v i)

def innerExpr (u v : Vec α) : Expr α :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def sqExpr (u : Vec α) : Expr α := innerExpr u u

def minorExpr (u v : Vec α) (i j : Fin 3) : Expr α :=
  u i * v j - u j * v i

def detExpr (u v w : Vec α) : Expr α :=
  u 0 * minorExpr v w 1 2 + u 1 * minorExpr v w 2 0 + u 2 * minorExpr v w 0 1

def endpointExpr (u w : Vec α) : Formula α :=
  let r := innerExpr u w
  .and (.le 0 r) (.and (.le r 1) (vecEq (scale r u) w))

def cramerExpr (u v w : Vec α) (i j : Fin 3) : Formula α :=
  let d := minorExpr u v i j
  let a := minorExpr w v i j
  let b := minorExpr w u i j
  .and (.lt 0 d) (.and (.le 0 a) (.and (.le a d) (.and (.le 0 b) (.and (.le b d)
    (vecEq (scale a u) (plus (scale d w) (scale b v)))))))

def crossing (u v w : Vec α) : Formula α :=
  .or (endpointExpr u w) (.or (endpointExpr u (plus w v))
    (.any (List.finRange 3) fun i => .any (List.finRange 3) fun j => cramerExpr u v w i j))

variable (ρ : α → ℝ) (u v w : Vec α)

@[simp] theorem realize_plus :
    Vec.realize ρ (plus u v) = Vec.realize ρ u + Vec.realize ρ v := by
  ext i; rfl

@[simp] theorem realize_minus :
    Vec.realize ρ (minus u v) = Vec.realize ρ u - Vec.realize ρ v := by
  ext i; rfl

@[simp] theorem realize_scale (r : Expr α) :
    Vec.realize ρ (scale r u) = r.eval ρ • Vec.realize ρ u := by
  ext i; rfl

@[simp] theorem vecEq_iff :
    (vecEq u v).Holds ρ ↔ Vec.realize ρ u = Vec.realize ρ v := by
  simp only [vecEq,Formula.holds_all,List.mem_finRange,true_implies,Formula.Holds]
  exact ⟨fun h => by ext i; exact h i, fun h i => congrArg (fun z : V => z i) h⟩

@[simp] theorem eval_innerExpr :
    (innerExpr u v).eval ρ = ⟪Vec.realize ρ u,Vec.realize ρ v⟫_ℝ := by
  simp [innerExpr, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

@[simp] theorem eval_sqExpr :
    (sqExpr u).eval ρ = ‖Vec.realize ρ u‖^2 := by
  rw [sqExpr,eval_innerExpr,real_inner_self_eq_norm_sq]

@[simp] theorem eval_minorExpr (i j : Fin 3) :
    (minorExpr u v i j).eval ρ = minor (Vec.realize ρ u) (Vec.realize ρ v) i j := rfl

@[simp] theorem eval_detExpr :
    (detExpr u v w).eval ρ = det (Vec.realize ρ u) (Vec.realize ρ v) (Vec.realize ρ w) := rfl

@[simp] theorem endpointExpr_iff :
    (endpointExpr u w).Holds ρ ↔ endpoint (Vec.realize ρ u) (Vec.realize ρ w) := by
  simp [endpointExpr,endpoint]

@[simp] theorem cramerExpr_iff (i j : Fin 3) :
    (cramerExpr u v w i j).Holds ρ ↔
      cramer (Vec.realize ρ u) (Vec.realize ρ v) (Vec.realize ρ w) i j := by
  simp [cramerExpr,cramer]

theorem crossing_iff (hu : ‖Vec.realize ρ u‖^2 = 1) (hv : ‖Vec.realize ρ v‖^2 = 1) :
    (crossing u v w).Holds ρ ↔ meets (Vec.realize ρ u) (Vec.realize ρ v) (Vec.realize ρ w) := by
  rw [segment_iff hu hv]
  simp [crossing]

assert_kernel_only eval_sqExpr
assert_kernel_only eval_detExpr
assert_kernel_only crossing_iff

end TetraStereo.Combinatorics.UniversalCarbon
