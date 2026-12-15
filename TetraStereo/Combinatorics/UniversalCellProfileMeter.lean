import TetraStereo.Combinatorics.UniversalCellProfileMeterTower

/-!
# Arithmetic RAM work for sign words and profile formulas

Each extension shares its tail with the old word. The emitted heads,
the three new list entries and their concatenation are all charged.
The exact work of word generation has a closed form. Matching a tower
with a word charges the integer comparisons actually used by each
colour, the conjunctions and the final empty or mismatch test.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open HexagonCage.Runtime

theorem words_length (n : ℕ) : (words n).length = 3^n := by
  have extend (ws : List (List ℤ)) :
      (ws.flatMap fun w => [(-1)::w,0::w,1::w]).length = ws.length * 3 := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      change 3 + ws.length * 3 = ws.length.succ * 3
      rw [Nat.succ_mul]
      exact Nat.add_comm _ _
  induction n with
  | zero => rfl
  | succ n ih => rw [words,extend,ih,pow_succ]

def wordsM : ℕ → Meter (List (List ℤ))
  | 0 => unitOp [[]]
  | n+1 => (wordsM n).next fun ws =>
    concatMap ws fun w => emit [-1,0,1] fun s => unitOp (s::w)

def wordsCost : ℕ → ℕ
  | 0 => 1
  | n+1 => wordsCost n + loop (3^n) (loop 3 1 + 3) + 1

@[simp] theorem wordsM_out (n : ℕ) : (wordsM n).out = words n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordsM,Meter.next,ih,words]
    rfl

theorem wordsM_steps (n : ℕ) : (wordsM n).steps = wordsCost n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsM,Meter.next,ih,wordsM_out,concatMap,emit,unitOp,cells_const,
      List.length_map,words_length,wordsCost]
    rfl

theorem wordsCost_exact (n : ℕ) : 2 * wordsCost n + 9 = 4*n + 11*3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordsCost,pow_succ]
    unfold loop
    omega

variable {σ : Type}

def colourM (e : Expr σ) (s : ℤ) : Meter (Formula σ) :=
  (unitOp (decide (s = -1))).next fun neg =>
    if neg then unitOp (.lt e 0) else
    (unitOp (decide (s = 0))).next fun zero =>
      if zero then unitOp (.eq e 0) else
      (unitOp (decide (s = 1))).next fun pos =>
        if pos then unitOp (.lt 0 e) else unitOp .bot

def colourCost (s : ℤ) : ℕ :=
  if s = -1 then 3 else if s = 0 then 5 else 7

@[simp] theorem colourM_out (e : Expr σ) (s : ℤ) : (colourM e s).out = colour e s := by
  simp only [colourM,colour,Meter.next,unitOp,decide_eq_true_eq]
  split_ifs <;> rfl

theorem colourM_steps (e : Expr σ) (s : ℤ) : (colourM e s).steps = colourCost s := by
  simp only [colourM,colourCost,Meter.next,unitOp,decide_eq_true_eq]
  split_ifs <;> rfl

def profileM : List (Expr (Option σ)) → List ℤ → Meter (Formula (Option σ))
  | [], [] => unitOp .top
  | e::es, s::w => (colourM e s).both (profileM es w) Formula.and
  | _, _ => unitOp .bot

def profileCost : List (Expr (Option σ)) → List ℤ → ℕ
  | _::es, s::w => colourCost s + profileCost es w + 1
  | _, _ => 1

@[simp] theorem profileM_out (es : List (Expr (Option σ))) (w : List ℤ) :
    (profileM es w).out = profile es w := by
  induction es generalizing w <;> cases w <;>
    simp_all only [profileM,profile,Meter.both,colourM_out,unitOp]

theorem profileM_steps (es : List (Expr (Option σ))) (w : List ℤ) :
    (profileM es w).steps = profileCost es w := by
  induction es generalizing w <;> cases w <;>
    simp_all only [profileM,profileCost,Meter.both,colourM_steps,unitOp]

assert_kernel_only words_length
assert_kernel_only wordsM_out
assert_kernel_only wordsM_steps
assert_kernel_only wordsCost_exact
assert_kernel_only colourM_out
assert_kernel_only colourM_steps
assert_kernel_only profileM_out
assert_kernel_only profileM_steps

end TetraStereo.Combinatorics.Universal.Cell
