import TetraStereo.Combinatorics.UniversalBinaryRational
import TetraStereo.Combinatorics.UniversalMeterRows

/-!
# Boolean evaluation of formulas on fraction inputs

The expression and all input widths specify a circuit. Leaves connect
to input wires or fixed constants. Products and sums of fractions use
only the Boolean arithmetic of the word layer. No simplification or
normalization of fractions is required. Even for a disjunction, both
sides are evaluated. The rational and real readings appear in proofs.
-/

namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime

variable {α : Type}

/-- Wire two independently computed fractions to one arithmetic or comparison circuit. -/
def feed {β : Type} (op : Fraction → Fraction → Meter β)
    (a b : Meter Fraction) : Meter β :=
  let r := op a.out b.out
  ⟨r.out,a.steps+b.steps+r.steps⟩

def eval (ρ : α → Fraction) : Expr α → Meter Fraction
  | .var i => ⟨ρ i,0⟩
  | .rat q => ⟨Fraction.encode q,0⟩
  | .add a b => feed Fraction.plus (eval ρ a) (eval ρ b)
  | .sub a b => feed Fraction.minus (eval ρ a) (eval ρ b)
  | .mul a b => feed Fraction.times (eval ρ a) (eval ρ b)

def check (ρ : α → Fraction) : Formula α → Meter Bool
  | .top => ⟨true,0⟩
  | .bot => ⟨false,0⟩
  | .lt a b => feed Fraction.lt (eval ρ a) (eval ρ b)
  | .le a b => feed Fraction.le (eval ρ a) (eval ρ b)
  | .eq a b => feed Fraction.eq (eval ρ a) (eval ρ b)
  | .and f g => (check ρ f).and (check ρ g)
  | .or f g => (check ρ f).or (check ρ g)
  | .not f => (check ρ f).localOp Bool.not

theorem eval_spec (ρ : α → Fraction) (h : ∀ i, (ρ i).Valid) (a : Expr α) :
    (eval ρ a).out.Valid ∧ (eval ρ a).out.read = a.evalQ (fun i => (ρ i).read) := by
  induction a with
  | var i => exact ⟨h i,rfl⟩
  | rat q => exact Fraction.encode_spec q
  | add a b u v =>
    simp only [eval,feed,Expr.evalQ,← u.2,← v.2]
    exact Fraction.plus_spec u.1 v.1
  | sub a b u v =>
    simp only [eval,feed,Expr.evalQ,← u.2,← v.2]
    exact Fraction.minus_spec u.1 v.1
  | mul a b u v =>
    simp only [eval,feed,Expr.evalQ,← u.2,← v.2]
    exact Fraction.times_spec u.1 v.1

theorem check_eq (ρ : α → Fraction) (h : ∀ i, (ρ i).Valid) (f : Formula α) :
    (check ρ f).out = f.check (fun i => (ρ i).read) := by
  induction f with
  | top | bot => rfl
  | lt a b | le a b | eq a b =>
    obtain ⟨va,ea⟩ := eval_spec ρ h a
    obtain ⟨vb,eb⟩ := eval_spec ρ h b
    apply Bool.eq_iff_iff.mpr
    simp only [check,feed,Formula.check,decide_eq_true_eq,Fraction.lt_spec va vb,
      Fraction.le_spec va vb,Fraction.eq_spec va vb,ea,eb]
  | and _ _ u v | or _ _ u v =>
    simp only [check,Meter.and,Meter.or,Meter.both,Formula.check,u,v]
  | not _ u => simp only [check,Meter.localOp,Formula.check,u]

theorem check_iff (ρ : α → Fraction) (h : ∀ i, (ρ i).Valid) (f : Formula α) :
    (check ρ f).out = true ↔ f.Holds (fun i => ((ρ i).read : ℝ)) := by
  rw [check_eq ρ h,Formula.check_iff]

assert_kernel_only eval_spec
assert_kernel_only check_eq
assert_kernel_only check_iff

end TetraStereo.Combinatorics.Universal.Binary
