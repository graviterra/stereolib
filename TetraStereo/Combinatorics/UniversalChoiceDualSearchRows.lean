import TetraStereo.Combinatorics.UniversalSyntax

/-!
# Compiling the nominal and budget rows of a distance certificate

Each measurement label contributes once, even for a repeated input
list. To express the sum of absolute values, branch on both signs at
each step and require the bound for every signed sum. This produces
exponentially many inequalities but needs no extra real variables.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual

variable {I M α : Type}

def addRows (f : M → Expr α) : List M → Expr α
  | [] => 0
  | m::ms => f m + addRows f ms

theorem addRows_eval (f : M → Expr α) (ρ : α → ℝ) (ms : List M) :
    (addRows f ms).eval ρ = (ms.map (fun m => (f m).eval ρ)).sum := by
  induction ms with
  | nil => simp [addRows]
  | cons m ms ih => simp [addRows,ih]

def budget : List M → Expr M → Formula M
  | [],k => .le 0 k
  | m::ms,k => .and (budget ms (k - .var m)) (budget ms (k + .var m))

theorem budget_iff (ms : List M) (w : M → ℝ) (k : Expr M) :
    (budget ms k).Holds w ↔ (ms.map (fun m => |w m|)).sum ≤ k.eval w := by
  induction ms generalizing k with
  | nil => simp [budget]
  | cons m ms ih =>
    simp only [budget,Formula.Holds,ih,Expr.eval,
      List.map_cons,List.sum_cons]
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

variable [DecidableEq M] [Fintype M] {ms : List M}

theorem sum_distinct (hm : ∀ m, m ∈ ms) (f : M → ℝ) :
    (ms.dedup.map f).sum = ∑ m, f m := by
  have full : ms.dedup.toFinset = Finset.univ := by
    ext m
    simp [hm]
  rw [← List.sum_toFinset _ (List.nodup_dedup _),full]

theorem nominal_iff (hm : ∀ m, m ∈ ms) (a : M → ℚ) (b : ℚ) (w : M → ℝ) :
    (Formula.eq (addRows (fun m => .var m * .rat (a m)) ms.dedup) (.rat b)).Holds w ↔
      ∑ m, w m * (a m:ℝ) = (b:ℝ) := by
  simp only [Formula.Holds,addRows_eval,sum_distinct hm,Expr.eval]

theorem budget_distinct (hm : ∀ m, m ∈ ms) (w : M → ℝ) (K : ℚ) :
    (budget ms.dedup (.rat K)).Holds w ↔ ∑ m, |w m| ≤ (K:ℝ) := by
  rw [budget_iff,sum_distinct hm,Expr.eval]

assert_kernel_only nominal_iff
assert_kernel_only budget_distinct

end TetraStereo.Combinatorics.Universal.Choice.Dual
