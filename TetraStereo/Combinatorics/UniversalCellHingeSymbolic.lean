import TetraStereo.Combinatorics.UniversalCellHingeCartesian

/-!
# Two free parameters for the clearance spectrum

False indexes the nonnegative clearance increment r and true indexes
the energy ceiling a. For weak and strict rules alike, two polynomial
comparisons suffice to replace the general motion formula on this domain.
-/

namespace TetraStereo.Combinatorics.Universal.Cell.Obstacle

open Energy Energy.ComponentCount Set

def compareF {α : Type} (tight : Bool) (v w : Expr α) : Formula α :=
  if tight then .lt v w else .le v w

def contactAt (tight : Bool) (r g : ℝ) : Prop :=
  if tight then (1+r)^2 < g else (1+r)^2 ≤ g

def total : Expr Axis := (5*y+3)*(5*y+3)+d*d

theorem total_eval (q : Config) :
    total.eval q = Hinge.strain.val (project q) + shift q ^ 2 := energy_eval q

def family (tight : Bool) : Formula (Axis ⊕ Bool) :=
  let radius : Expr (Axis ⊕ Bool) := 1 + .var (.inr false)
  .and ((Hinge.hard.rename some).rename Sum.inl)
    (.and (.le 0 (d.rename Sum.inl))
      (.and (compareF tight (radius*radius) (gapExpr.rename Sum.inl))
        (.le (total.rename Sum.inl) (.var (.inr true)))))

def query (tight : Bool) : Formula Bool :=
  motion vars (family tight) (fun i => .rat (start i)) (fun i => .rat (finish i)) false

def frontier (tight : Bool) : Formula Bool :=
  let r : Expr Bool := .var false
  let a : Expr Bool := .var true
  .and (compareF tight ((1+r)*(1+r)) (.rat (13/5))) (compareF tight (4+r*r) a)

variable (tight : Bool) (b : Bool → ℝ)

theorem family_eq :
    fibre (family tight) b =
      space (fun p u => contactAt tight (b false) (gap p u)) (b true) := by
  ext q
  have e : Sum.elim q b ∘ Sum.inl = q := rfl
  have hr : Hinge.hard.Holds (q ∘ some) ↔ project q ∈ region Hinge.hard Hinge.strain :=
    ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
  cases tight <;>
    simp only [fibre,mem_setOf_eq,family,Formula.Holds,Formula.holds_rename,Expr.eval_rename,
      e,hr,gapExpr_eval,total_eval,space,contactAt,compareF,Bool.false_eq_true,
      ↓reduceIte] <;> norm_num [shift,d,sq]

theorem query_iff :
    (query tight).Holds b ↔
      Cartesian (fun g _ => contactAt tight (b false) g) (b true) := by
  rw [query,motion_iff _ _ _ _ _ full,family_eq,cartesian_iff]
  rfl

/-- The input is a genuine clearance increment. The radius never
drops below the nominal contact distance of one. -/
theorem symbolic_frontier (hr : 0 ≤ b false) :
    (query tight).Holds b ↔ (frontier tight).Holds b := by
  rw [query_iff]
  cases tight
  · change Cartesian (fun g _ => (1+b false)^2 ≤ g) (b true) ↔ _
    rw [cartesian_weak _ hr]
    norm_num [frontier,compareF,sq]
  change Cartesian (fun g _ => (1+b false)^2 < g) (b true) ↔ _
  rw [cartesian_strict _ hr]
  norm_num [frontier,compareF,sq]

def assign (r a : ℚ) (i : Bool) := if i then a else r
def check (r a : ℚ) := (frontier tight).check (assign r a)

theorem check_eq (r a : ℚ) (hr : 0 ≤ r) :
    check tight r a = (query tight).check (assign r a) := by
  have h : 0 ≤ realPoint (assign r a) false := by simpa [realPoint,assign] using hr
  rw [check,Bool.eq_iff_iff,Formula.check_iff,Formula.check_iff]
  exact (symbolic_frontier tight (realPoint (assign r a)) h).symm

assert_kernel_only family_eq
assert_kernel_only query_iff
assert_kernel_only symbolic_frontier
assert_kernel_only check_eq

-- At distance 3/2 the exact energy transition is 17/4.
#guard check false (1/2) (17/4)
#guard !check false (1/2) (17/4 - 1/1000000)
#guard !check true (1/2) (17/4)
#guard check true (1/2) (17/4 + 1/1000000)

-- The endpoint cap applies independently of how high the energy is.
#guard check true (61/100) 5
#guard !check false (62/100) 1000000

end TetraStereo.Combinatorics.Universal.Cell.Obstacle
