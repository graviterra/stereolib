import TetraStereo.Combinatorics.UniversalChoiceSlice
import TetraStereo.Combinatorics.UniversalChoiceLine
import TetraStereo.Combinatorics.UniversalJoin

/-!
# An exact bivariate line from two algebraic root codes

The external variables are b and t in this order. Use one auxiliary
variable for the slope y and read the intercept code at t − b y.
Projecting that variable preserves the selected real branches,
including repeated polynomial roots. A malformed code gives no line.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell

def interceptExpr : Expr (Fin 3) := .var 1 - .var 0 * .var 2

def incidence (c d : RootCode) : Formula (Fin 3) :=
  (Join.substF (fun _ => interceptExpr) (Choice.pin 2 c)).and (Choice.pin 2 d)

def graph (c d : RootCode) : Formula (Fin 2) :=
  (eliminate 2 (incidence c d)).rename ![0,1,0]

theorem graph_relation (c d : RootCode) (b t : ℝ) :
    (graph c d).Holds ![b,t] ↔ ∃ y : ℝ, Represents c (t-b*y) ∧ Represents d y := by
  rw [graph,Formula.holds_rename,eliminate_iff]
  apply exists_congr
  intro y
  simp [incidence,Join.holds_substF,Choice.pin_iff,interceptExpr,Function.update]

theorem graph_iff {c d : RootCode} {x y : ℝ} (hx : Represents c x) (hy : Represents d y)
    (b t : ℝ) : (graph c d).Holds ![b,t] ↔ t = x+b*y := by
  rw [graph_relation]
  constructor
  · rintro ⟨u,h,g⟩
    obtain rfl := g.unique hy
    exact sub_eq_iff_eq_add.mp (h.unique hx)
  intro e
  exact ⟨y,by rw [e,add_sub_cancel_right]; exact hx,hy⟩

def fixed (b : ℕ) : Fin 2 → Expr (Fin 2) := ![.rat b,.var 1]

def atIndex (f : Formula (Fin 2)) (b : ℕ) : Formula Unit :=
  (Join.substF (fixed b) f).rename fun _ => ()

theorem atIndex_iff (f : Formula (Fin 2)) (b : ℕ) (t : ℝ) :
    (atIndex f b).Holds (fun _ => t) ↔ f.Holds ![(b:ℝ),t] := by
  rw [atIndex,Formula.holds_rename,Join.holds_substF]
  apply iff_of_eq
  apply congrArg (fun ρ => f.Holds ρ)
  funext i
  fin_cases i <;> simp [fixed]

def pinAt (f : Formula (Fin 2)) (b : ℕ) : RootCode :=
  Choice.pickCode (atIndex f b)

theorem pinAt_unique {f : Formula (Fin 2)} {b : ℕ} {u : ℝ}
    (h : ∀ t : ℝ, f.Holds ![(b:ℝ),t] ↔ t = u) : Represents (pinAt f b) u := by
  have ok (t : ℝ) := (atIndex_iff f b t).trans (h t)
  have sat : (atIndex f b).Sat := ⟨fun _ => u,(ok u).mpr rfl⟩
  obtain ⟨t,pick,_⟩ := Choice.select_exists (atIndex f b) sat
  have e := (ok t).mp (Choice.select_holds _ t pick)
  exact e ▸ Choice.pickCode_spec _ t pick

theorem pinAt_spec {f : Formula (Fin 2)} {x y : ℝ}
    (h : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) (b : ℕ) :
    Represents (pinAt f b) (x+(b:ℝ)*y) :=
  pinAt_unique (h b)

theorem graph_pinAt {c d : RootCode} {x y : ℝ} (hx : Represents c x) (hy : Represents d y)
    (b : ℕ) : Represents (pinAt (graph c d) b) (x+(b:ℝ)*y) :=
  pinAt_spec (graph_iff hx hy) b

theorem pinAt_degree (f : Formula (Fin 2)) (b : ℕ) :
    (readCoeffs (pinAt f b).1).natDegree ≤ Energy.cutBound () (atIndex f b) + 1 :=
  Choice.pickCode_degree _

assert_kernel_only graph_relation
assert_kernel_only graph_iff
assert_kernel_only atIndex_iff
assert_kernel_only pinAt_unique
assert_kernel_only pinAt_spec
assert_kernel_only graph_pinAt
assert_kernel_only pinAt_degree

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
