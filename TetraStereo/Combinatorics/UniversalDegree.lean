import TetraStereo.Combinatorics.UniversalGraph
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Degree of the common-realization constraints

Formal degree gives a computable bound even before cancellation. Its
semantic interpretation is the total degree of a multivariate polynomial
over the rationals. The input shell formulas are quadratic. The carbon
formulas are at most cubic, including the full closed-segment test.
These bounds concern the input, before variable elimination.
-/

namespace TetraStereo.Combinatorics.Universal

open HexagonCage

variable {α I ι : Type}

def Expr.degree : Expr α → ℕ
  | .var _ => 1
  | .rat _ => 0
  | .add a b | .sub a b => max a.degree b.degree
  | .mul a b => a.degree + b.degree

noncomputable def Expr.polynomial : Expr α → MvPolynomial α ℚ
  | .var i => MvPolynomial.X i
  | .rat q => MvPolynomial.C q
  | .add a b => a.polynomial + b.polynomial
  | .sub a b => a.polynomial - b.polynomial
  | .mul a b => a.polynomial * b.polynomial

theorem Expr.polynomial_eval (ρ : α → ℝ) (e : Expr α) :
    MvPolynomial.aeval ρ e.polynomial = e.eval ρ := by
  induction e <;> simp_all [polynomial]

theorem Expr.polynomial_degree (e : Expr α) : e.polynomial.totalDegree ≤ e.degree := by
  induction e with
  | var i => simp [polynomial,degree]
  | rat q => simp [polynomial,degree]
  | add _ _ h k =>
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max h k)
  | sub _ _ h k =>
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le_max h k)
  | mul _ _ h k =>
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h k)

/-- Every comparison uses operands of at most the prescribed degree. -/
def Formula.Bounded (n : ℕ) : Formula α → Prop
  | .top | .bot => True
  | .lt x y | .le x y | .eq x y => x.degree ≤ n ∧ y.degree ≤ n
  | .and a b | .or a b => a.Bounded n ∧ b.Bounded n
  | .not a => a.Bounded n

theorem Formula.Bounded.mono {f : Formula α} {n m : ℕ} (h : f.Bounded n) (e : n ≤ m) :
    f.Bounded m := by
  induction f with
  | top | bot => trivial
  | lt _ _ | le _ _ | eq _ _ => exact ⟨h.1.trans e,h.2.trans e⟩
  | and _ _ a b | or _ _ a b => exact ⟨a h.1,b h.2⟩
  | not _ a => exact a h

theorem Formula.bounded_all (n : ℕ) (xs : List ι) (f : ι → Formula α) :
    (all xs f).Bounded n ↔ ∀ i ∈ xs, (f i).Bounded n := by
  induction xs with
  | nil => simp [all,Bounded]
  | cons i xs ih =>
    rw [show all (i::xs) f = (f i).and (all xs f) by rfl,Bounded,ih]
    simp

theorem Formula.bounded_any (n : ℕ) (xs : List ι) (f : ι → Formula α) :
    (any xs f).Bounded n ↔ ∀ i ∈ xs, (f i).Bounded n := by
  induction xs with
  | nil => simp [any,Bounded]
  | cons i xs ih =>
    rw [show any (i::xs) f = (f i).or (any xs f) by rfl,Bounded,ih]
    simp

private theorem bounded_guard (n : ℕ) (P : Prop) [Decidable P] (f : Formula α) :
    (UniversalShell.guardTest P f).Bounded n ↔ (P → f.Bounded n) := by
  by_cases h : P <;> simp [UniversalShell.guardTest,h,Formula.Bounded]

variable (G : I → I → Prop) [DecidableEq I] [DecidableRel G]
  (atoms : List I) (hands : List (Hand I)) (capped : Bool)

open UniversalCarbon in
theorem carbon_cubic : (UniversalCarbon.compile G atoms hands siteVec).Bounded 3 := by
  simp [UniversalCarbon.compile,compileEdges,distinct,bonds,spans,clear,orient,
    crossing,endpointExpr,cramerExpr,vecEq,detExpr,minorExpr,sqExpr,innerExpr,
    scale,minus,plus,siteVec,Formula.Bounded,Formula.bounded_all,Formula.bounded_any,
    Expr.degree]

open UniversalShell in
theorem shell_quadratic : (UniversalShell.compile G atoms siteVec rayVec).Bounded 2 := by
  simp [UniversalShell.compile,vacantTest,ccExpr,chExpr,hhExpr,same,tetra3,diff,
    carbonPM,tipPM,sq3,dot3,sum3,siteVec,rayVec,Formula.imp,Formula.Bounded,
    Formula.bounded_all,Formula.bounded_any,bounded_guard,Expr.degree]

theorem graphFormula_cubic : (graphFormula G atoms hands capped).Bounded 3 := by
  cases capped
  · exact carbon_cubic G atoms hands
  exact ⟨carbon_cubic G atoms hands,(shell_quadratic G atoms).mono (by decide)⟩

assert_kernel_only Expr.polynomial_eval
assert_kernel_only Expr.polynomial_degree
assert_kernel_only graphFormula_cubic
assert_kernel_only shell_quadratic

end TetraStereo.Combinatorics.Universal
