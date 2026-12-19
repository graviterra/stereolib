import TetraStereo.Combinatorics.UniversalSpinSquareWords
import Mathlib.Data.Fintype.Perm

/-!
# Rational trace tables

A row stores one rational for each site permutation. Each exchange
step reads the preceding row and immediately evaluates one layer of
arithmetic. A joint step computes both squares from the same row.
The number of rows needed is linear in the moment order, although a row
still has factorial size and the association list uses linear lookup.
-/
namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Equiv LinearMap Binary Lattice.Network Universal

variable {I : Type} [Fintype I] [LinearOrder I]

private abbrev Row (I : Type) := List (Perm I × ℚ)

private def cell (g : Perm I) : Row I → ℚ
  | [] => 0
  | (p,q) :: xs => if g = p then q else cell g xs

private def tabulate (f : Perm I → ℚ) : Row I :=
  (permsOfList (Finset.univ.sort (· ≤ ·))).map fun g => (g, f g)

private theorem cell_tabulate (g : Perm I) (f : Perm I → ℚ) :
    cell g (tabulate f) = f g := by
  have aux (l : List (Perm I)) (h : g ∈ l) :
      cell g (l.map fun p => (p,f p)) = f g := by
    induction l with
    | nil => simp at h
    | cons p l ih =>
      by_cases eq : g = p
      · subst p
        simp [cell]
      · simp only [List.mem_cons, eq, false_or] at h
        simp only [List.map_cons, cell, if_neg eq, ih h]
  exact aux _ (mem_permsOfList_of_mem fun _ _ => by simp)

/-- Evaluate one layer with the stored rational values as literals. -/
private def advance (J : I → I → ℚ) (E : ℚ) (t : Row I) : Row I :=
  tabulate fun g =>
    (wordStep (α := Unit) (fun i j => .rat (J i j)) (.rat E)
      (fun p => .rat (cell p t)) g).evalQ (fun _ => 0)

private def Accurate (t : Row I) (T : Module.End ℂ (Space I)) : Prop :=
  ∀ g, (cell g t : ℂ) = trace ℂ (Space I) (action I g * T)

private theorem advance_trace (J : I → I → ℚ) (E : ℚ)
    {t : Row I} {T : Module.End ℂ (Space I)} (h : Accurate t T) :
    Accurate (advance J E t) (shift (H (fun i j => (J i j : ℝ))) (E : ℝ) * T) := by
  intro g
  rw [advance, cell_tabulate, ← Complex.ofReal_ratCast, Expr.evalQ_cast]
  exact wordStep_eval (α := Unit) (fun i j => .rat (J i j)) (.rat E)
    (fun p => .rat (cell p t)) g _ T h

private def combine (a b : Row I) : Row I :=
  tabulate fun g => -(cell g a) - cell g b

private def jointAdvance (J : I → I → ℚ) (E s : ℚ) (t : Row I) : Row I :=
  let energy := advance J E
  let spin := advance (I := I) (fun _ _ => 1) s
  combine (energy (energy t)) (spin (spin t))

private theorem jointAdvance_trace (J : I → I → ℚ) (E s : ℚ)
    {t : Row I} {T : Module.End ℂ (Space I)} (h : Accurate t T) :
    Accurate (jointAdvance J E s t)
      (reject (shift (H (fun i j => (J i j : ℝ))) (E : ℝ))
        (shift (HalfSpin.casimir (basis I)) (s : ℝ)) * T) := by
  intro g
  have a := advance_trace J E (advance_trace J E h) g
  have b := advance_trace (fun _ _ => 1) s (advance_trace (fun _ _ => 1) s h) g
  have spin : H (I := I) (fun _ _ => ((1 : ℚ) : ℝ)) = HalfSpin.casimir (basis I) := by
    simp [H, HalfSpin.casimir_eq]
  rw [spin] at b
  rw [jointAdvance, combine, cell_tabulate, Rat.cast_sub, Rat.cast_neg, a, b]
  simp only [reject, sub_mul, neg_mul, mul_sub, mul_neg, map_sub, map_neg, mul_assoc]

private def iterateRows (step : Row I → Row I) : ℕ → Row I
  | 0 => tabulate fun g => fixedStrings g
  | k+1 => step (iterateRows step k)

private theorem iterate_trace (step : Row I → Row I) (A : Module.End ℂ (Space I))
    (h : ∀ {t T}, Accurate t T → Accurate (step t) (A * T)) (k : ℕ) :
    Accurate (iterateRows step k) (A ^ k) := by
  induction k with
  | zero =>
    intro g
    rw [iterateRows, cell_tabulate, Rat.cast_natCast, pow_zero, mul_one, fixedStrings_trace]
  | succ k ih =>
    rw [iterateRows, pow_succ']
    exact h ih

variable (J : I → I → ℚ) (E s : ℚ) (k : ℕ) (g : Perm I)

/-- Twisted moment of the shifted exchange from exact rational weights. -/
def wordQ : ℚ := cell g (iterateRows (advance J E) k)

/-- Twisted moment of the negative sum of two shifted squares. -/
def jointQ : ℚ := cell g (iterateRows (jointAdvance J E s) k)

theorem wordQ_trace :
    (wordQ J E k g : ℂ) = trace ℂ (Space I)
      (action I g * shift (H (fun i j => (J i j : ℝ))) (E : ℝ) ^ k) :=
  iterate_trace (advance J E) _ (advance_trace J E) k g

theorem jointQ_trace :
    (jointQ J E s k g : ℂ) = trace ℂ (Space I)
      (action I g * (reject (shift (H (fun i j => (J i j : ℝ))) (E : ℝ))
        (shift (HalfSpin.casimir (basis I)) (s : ℝ))) ^ k) :=
  iterate_trace (jointAdvance J E s) _ (jointAdvance_trace J E s) k g

section
variable {α : Type} (K : I → I → Expr α) (F r : Expr α) (ρ : α → ℚ)

theorem wordQ_eval :
    wordQ (fun i j => (K i j).evalQ ρ) (F.evalQ ρ) k g =
      (wordMoment K F k g).evalQ ρ := by
  apply Rat.cast_injective (α := ℂ)
  rw [wordQ_trace, ← Complex.ofReal_ratCast, Expr.evalQ_cast _ (wordMoment K F k g), wordMoment_eval]
  simp only [Expr.evalQ_cast]

theorem jointQ_eval :
    jointQ (fun i j => (K i j).evalQ ρ) (F.evalQ ρ) (r.evalQ ρ) k g =
      (jointWord K F r k g).evalQ ρ := by
  apply Rat.cast_injective (α := ℂ)
  rw [jointQ_trace, ← Complex.ofReal_ratCast, Expr.evalQ_cast _ (jointWord K F r k g), jointWord_eval]
  simp only [Expr.evalQ_cast]
end

/-- The current row and all earlier rows in reverse order. -/
private def scanRows (step : Row I → Row I) : ℕ → Row I × List (Row I)
  | 0 => (iterateRows step 0, [])
  | k+1 =>
    let prev := scanRows step k
    (step prev.1, prev.1 :: prev.2)

private theorem scanRows_eq (step : Row I → Row I) (k : ℕ) :
    scanRows step k =
      (iterateRows step k, ((List.range k).map (iterateRows step)).reverse) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scanRows, ih, List.range_succ, iterateRows]

/-- A concrete array keeps a batch of moments shared across calls. -/
structure TraceCache (I : Type) where
  rows : Array (List (Perm I × ℚ))
  fallback : ℕ → List (Perm I × ℚ)

def TraceCache.read (t : TraceCache I) (n : ℕ) (p : Perm I) : ℚ :=
  cell p (if h : n < t.rows.size then t.rows[n] else t.fallback n)

instance : CoeFun (TraceCache I) (fun _ => ℕ → Perm I → ℚ) := ⟨TraceCache.read⟩

private def cached (step : Row I → Row I) (depth : ℕ) : TraceCache I :=
  let scan := scanRows step depth
  let rows := (scan.1 :: scan.2).reverse.toArray
  ⟨rows, iterateRows step⟩

private theorem cached_eq (step : Row I → Row I) (depth n : ℕ) (p : Perm I) :
    (cached step depth).read n p = cell p (iterateRows step n) := by
  have rows : ((scanRows step depth).1 :: (scanRows step depth).2).reverse =
      (List.range (depth+1)).map (iterateRows step) := by
    simp [scanRows_eq, List.range_succ]
  simp only [TraceCache.read, cached, rows]
  split
  · simp
  · rfl

/-- Bind once to reuse the rows through the requested order at all permutations.
Higher orders remain exact and are computed on demand. -/
def wordCache (depth : ℕ) : TraceCache I := cached (advance J E) depth

/-- Shared rows for a batch of joint moments. -/
def jointCache (depth : ℕ) : TraceCache I := cached (jointAdvance J E s) depth

theorem wordCache_eq (depth : ℕ) : wordCache J E depth k g = wordQ J E k g := by
  exact cached_eq _ _ _ _

theorem jointCache_eq (depth : ℕ) : jointCache J E s depth k g = jointQ J E s k g := by
  exact cached_eq _ _ _ _

assert_kernel_only wordCache_eq
assert_kernel_only jointCache_eq
assert_kernel_only wordQ_trace
assert_kernel_only jointQ_trace
assert_kernel_only wordQ_eval
assert_kernel_only jointQ_eval

end TetraStereo.Combinatorics.SpinReturn.Positive
