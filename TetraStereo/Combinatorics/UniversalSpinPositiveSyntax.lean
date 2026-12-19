import TetraStereo.Combinatorics.UniversalQuantified

/-!
# A positive spectral filter as a formula in the original variables

The moments may depend on a common position or on any other real
parameters. The filter coefficients occupy a fresh block of names.
Only that block is eliminated. Every free value stays fixed, including
when the outer formula is part of a larger molecular constraint.
-/
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Universal

def Fits (d : ℕ) (m : ℕ → ℝ) (a : Fin d → ℝ) : Prop :=
  (∀ j, 0 ≤ a j) ∧
  (∀ j : Fin d, j.val = 0 → a j = 1) ∧
  (∑ j : Fin d, a j * m j.val) ≠ 0 ∧
  ∀ i : Fin d, (∑ j : Fin d, a j * m (i.val + 1 + j.val)) = 0

variable {α : Type} {d : ℕ}

private def dot (m : ℕ → Expr α) (i : ℕ) : List (Fin d) → Expr (Fin d ⊕ α)
  | [] => 0
  | j :: js => .add (.mul (.var (.inl j)) ((m (i + j.val)).rename Sum.inr)) (dot m i js)

private theorem dot_eval (m : ℕ → Expr α) (a : Fin d → ℝ) (ρ : α → ℝ) (i : ℕ) :
    (dot m i (List.finRange d)).eval (Sum.elim a ρ) =
      ∑ j : Fin d, a j * (m (i + j.val)).eval ρ := by
  rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
  generalize List.finRange d = js
  induction js with
  | nil => simp [dot]
  | cons j js ih =>
    simp only [dot, Expr.eval, Sum.elim_inl, Expr.eval_rename, ih, List.map_cons, List.sum_cons]
    rfl

private def rows (d : ℕ) (m : ℕ → Expr α) : Formula (Fin d ⊕ α) :=
  let js := List.finRange d
  .and (Formula.all js fun j => .le 0 (.var (.inl j)))
    (.and (Formula.all js fun j => if j.val = 0 then .eq (.var (.inl j)) 1 else .top)
      (.and (.not (.eq (dot m 0 js) 0))
        (Formula.all js fun i => .eq (dot m (i.val + 1) js) 0)))

private theorem rows_iff (m : ℕ → Expr α) (a : Fin d → ℝ) (ρ : α → ℝ) :
    (rows d m).Holds (Sum.elim a ρ) ↔ Fits d (fun i => (m i).eval ρ) a := by
  have norm (j : Fin d) :
      (if j.val = 0 then (Formula.eq (.var (.inl j)) 1) else .top).Holds (Sum.elim a ρ) ↔
        (j.val = 0 → a j = 1) := by
    by_cases h : j.val = 0 <;> simp [h]
  simp [rows, Fits, dot_eval, norm]

/-- Substitute zeros for the eliminated block. This works even when
there are no parameter names to use as fillers. -/
private def closeExpr : Expr (Fin d ⊕ α) → Expr α
  | .var (.inl _) => 0
  | .var (.inr x) => .var x
  | .rat r => .rat r
  | .add p q => .add (closeExpr p) (closeExpr q)
  | .sub p q => .sub (closeExpr p) (closeExpr q)
  | .mul p q => .mul (closeExpr p) (closeExpr q)

private def close : Formula (Fin d ⊕ α) → Formula α
  | .top => .top
  | .bot => .bot
  | .eq p q => .eq (closeExpr p) (closeExpr q)
  | .le p q => .le (closeExpr p) (closeExpr q)
  | .lt p q => .lt (closeExpr p) (closeExpr q)
  | .and p q => .and (close p) (close q)
  | .or p q => .or (close p) (close q)
  | .not p => .not (close p)

private theorem closeExpr_eval (e : Expr (Fin d ⊕ α)) (ρ : α → ℝ) :
    (closeExpr e).eval ρ = e.eval (Sum.elim (fun _ => 0) ρ) := by
  induction e with
  | var i => cases i <;> simp [closeExpr]
  | _ => simp_all [closeExpr]

private theorem close_iff (f : Formula (Fin d ⊕ α)) (ρ : α → ℝ) :
    (close f).Holds ρ ↔ f.Holds (Sum.elim (fun _ => 0) ρ) := by
  induction f <;> simp_all [close, closeExpr_eval]

def hide [DecidableEq α] (f : Formula (Fin d ⊕ α)) : Formula α :=
  close (Quantified.exList ((List.finRange d).map Sum.inl) (.atom f)).compile

theorem hide_iff [DecidableEq α] (f : Formula (Fin d ⊕ α)) (ρ : α → ℝ) :
    (hide f).Holds ρ ↔ ∃ a, f.Holds (Sum.elim a ρ) := by
  rw [hide, close_iff, Quantified.compile_iff, Quantified.exists_left _ List.mem_finRange]
  rfl

/-- A quantifier-free test for existence of the nonnegative coefficients. -/
def test [DecidableEq α] (d : ℕ) (m : ℕ → Expr α) : Formula α :=
  hide (rows d m)

theorem test_iff [DecidableEq α] (d : ℕ) (m : ℕ → Expr α) (ρ : α → ℝ) :
    (test d m).Holds ρ ↔ ∃ a, Fits d (fun i => (m i).eval ρ) a := by
  rw [test, hide_iff]
  exact exists_congr fun a => rows_iff m a ρ

/-- Require the same coefficients that pass the moment test to produce
the requested value on a second sequence of moments. -/
def readTest [DecidableEq α] (d : ℕ) (m t : ℕ → Expr α) (z : Expr α) : Formula α :=
  hide ((rows d m).and (.eq (dot t 0 (List.finRange d)) (z.rename Sum.inr)))

theorem readTest_iff [DecidableEq α] (d : ℕ) (m t : ℕ → Expr α) (z : Expr α) (ρ : α → ℝ) :
    (readTest d m t z).Holds ρ ↔
      ∃ a, Fits d (fun i => (m i).eval ρ) a ∧
        (∑ j : Fin d, a j * (t j.val).eval ρ) = z.eval ρ := by
  rw [readTest, hide_iff]
  apply exists_congr
  intro a
  simp only [Formula.Holds, rows_iff, dot_eval, Nat.zero_add, Expr.eval_rename]
  rfl

assert_kernel_only hide_iff
assert_kernel_only test_iff
assert_kernel_only readTest_iff

end TetraStereo.Combinatorics.SpinReturn.Positive
