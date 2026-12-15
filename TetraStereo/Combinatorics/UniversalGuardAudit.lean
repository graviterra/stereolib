import TetraStereo.Combinatorics.UniversalDesignTable

/-!
# A table-independent bank of algebraic counterexamples

Project once per word. Save one algebraic design for each attainable
answer to that word, including false. A query tests only presence bits.
The domain is the set quantified over, so an empty domain passes vacuously.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Audit
open Design Choice Choice.Orbit.Cut HexagonCage.Runtime Work

variable {X P W : Type}
structure Row (P W : Type) where
  word : W
  no : Option (Record P)
  yes : Option (Record P)

def Row.read (r : Row P W) (b : Bool) := if b then r.yes else r.no

def part (D g : Formula P) (b : Bool) := D.and (accept g (some b))

variable [DecidableEq X] [DecidableEq P]
  (xs : List X) (ps : List P) (ws : List W) (F : Family X P W) (D : Formula P)

def build (w : W) :=
  (projectLeftM xs ps (F w)).next fun g =>
    (unitOp (part D g false) |>.next (produceM ps)).both
      (unitOp (part D g true) |>.next (produceM ps)) (Row.mk w)

def bank := emit ws (build xs ps F D)

def price := cells ws fun w =>
  let g := front xs ps F w
  projectLeftCost xs ps (F w) +
    (1 + produceCost ps (part D g false) + 1 +
      (1 + produceCost ps (part D g true) + 1) + 1) + 1

theorem bank_spec :
    (bank xs ps ws F D).out.length = ws.length ∧
    (bank xs ps ws F D).steps = price xs ps ws F D := by
  simp only [bank,emit,build,Meter.next,Meter.both,unitOp,List.length_map,
    projectLeftM_out,projectLeftM_steps,produceM_steps,price,front,and_self]

theorem read (w : W) (b : Bool) :
    (build xs ps F D w).out.read b = extract ps (part D (front xs ps F w) b) := by
  cases b <;> simp [build,Meter.next,Meter.both,unitOp,Row.read,extract,front]

def clean (T : Table W) (r : Row P W) : Bool :=
  match T r.word with
  | none => true
  | some b => (r.read (!b)).isNone

def ask (rows : List (Row P W)) (T : Table W) := forAll rows fun r => unitOp (clean T r)

theorem ask_steps (T : Table W) :
    (ask (bank xs ps ws F D).out T).steps = loop ws.length 1 := by
  simp only [ask,forAll,unitOp,cells_const,(bank_spec xs ps ws F D).1]

variable {xs ps ws} (hx : ∀ i, i ∈ xs) (hp : ∀ i, i ∈ ps) (hw : ∀ i, i ∈ ws)
include hx hp

theorem holds (w : W) (b : Bool) (u : P → ℝ) :
    (part D (front xs ps F w) b).Holds u ↔
      D.Holds u ∧ (possible F u w ↔ b = true) := by
  simp [part,accept_iff,front_iff F hx hp]

theorem record_iff (w : W) (b : Bool) :
    (∃ u, D.Holds u ∧ (possible F u w ↔ b = true)) ↔
    ∃ a, (build xs ps F D w).out.read b = some a ∧ (∃! u, States a u) ∧
      ∀ u, States a u → (D.Holds u ∧ (possible F u w ↔ b = true)) ∧
        ∀ i, IsAlgebraic ℚ (u i) := by
  rw [read]
  simpa only [Formula.Sat,holds F D hx hp] using
    extract_exact hp (part D (front xs ps F w) b)

theorem clean_iff (T : Table W) (w : W) :
    clean T (build xs ps F D w).out = true ↔
      ∀ u, D.Holds u → ∀ b, T w = some b → (possible F u w ↔ b = true) := by
  have e : (build xs ps F D w).out.word = w := rfl
  unfold clean
  rw [e]
  cases T w with
  | none => simp
  | some b =>
    cases b <;> simp [read,extract_none hp,Formula.Sat,holds F D hx hp]

include hw in
theorem ask_iff (T : Table W) :
    (ask (bank xs ps ws F D).out T).out = true ↔
      ∀ u, D.Holds u → fits F D T u := by
  simp only [ask,forAll,unitOp,bank,emit,List.all_map,List.all_eq_true,Function.comp_apply,
    clean_iff F D hx hp,hw,true_implies]
  exact ⟨fun h u d => ⟨d,fun w => h w u d⟩,fun h w u d => (h u d).2 w⟩

assert_kernel_only bank_spec
assert_kernel_only ask_steps
assert_kernel_only record_iff
assert_kernel_only ask_iff
end TetraStereo.Combinatorics.Universal.Guard.Audit
