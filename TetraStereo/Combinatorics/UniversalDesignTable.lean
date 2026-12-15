import TetraStereo.Combinatorics.UniversalOrbitTensorProgram
import TetraStereo.Combinatorics.UniversalChoiceProgram

/-!
# Inverse design from partial or complete stereochemical observations

The family has a single design block P shared by all words. X holds
the private coordinates of a realization, with a fresh existential
quantifier for each observation. A negative observation rejects the
whole projected set of successful designs for that word.
-/
namespace TetraStereo.Combinatorics.Universal.Design
open Choice Choice.Orbit.Cut HexagonCage.Runtime Work

variable {X P W : Type}
abbrev Family (X P W : Type) := W → Formula (X ⊕ P)
abbrev Table (W : Type) := W → Option Bool

def possible (F : Family X P W) (u : P → ℝ) (w : W) :=
  ∃ x, (F w).Holds (Sum.elim x u)

def fits (F : Family X P W) (D : Formula P) (T : Table W) (u : P → ℝ) :=
  D.Holds u ∧ ∀ w b, T w = some b → (possible F u w ↔ b = true)

def accept (g : Formula P) : Option Bool → Formula P
  | none => .top
  | some false => g.not
  | some true => g

theorem accept_iff (g : Formula P) (o : Option Bool) (u : P → ℝ) :
    (accept g o).Holds u ↔ ∀ b, o = some b → (g.Holds u ↔ b = true) := by
  cases o with
  | none => simp [accept,Formula.Holds]
  | some b => cases b <;> simp [accept,Formula.Holds]

variable [DecidableEq X] [DecidableEq P]
  (xs : List X) (ps : List P) (ws : List W) (F : Family X P W)
  (D : Formula P) (T : Table W)

def front (w : W) := projectLeft xs ps (F w)
def region := D.and (.all ws fun w => accept (front xs ps F w) (T w))
def regionM :=
  (foldM .top Formula.and (fun w =>
    (projectLeftM xs ps (F w)).localOp (fun g => accept g (T w))) ws).localOp D.and
def price := cells ws (fun w => projectLeftCost xs ps (F w) + 1) + 1

theorem region_spec : (regionM xs ps ws F D T).out = region xs ps ws F D T ∧
    (regionM xs ps ws F D T).steps = price xs ps ws F := by
  simp only [regionM,Meter.localOp,foldM_out,foldM_steps,projectLeftM_steps,
    projectLeftM_out,price,region,front,Formula.all,and_self]

def solve := (regionM xs ps ws F D T).next (produceM ps)

theorem solve_spec : (solve xs ps ws F D T).out = extract ps (region xs ps ws F D T) ∧
    (solve xs ps ws F D T).steps =
    price xs ps ws F + produceCost ps (region xs ps ws F D T) + 1 := by
  obtain ⟨o,s⟩ := region_spec xs ps ws F D T
  simp only [solve,Meter.next,o,s,produceM_out,produceM_steps,extract,and_self]

variable {xs ps ws} (hx : ∀ i, i ∈ xs) (hp : ∀ i, i ∈ ps) (hw : ∀ i, i ∈ ws)

include hx hp in
theorem front_iff (u : P → ℝ) (w : W) :
    (front xs ps F w).Holds u ↔ possible F u w :=
  projectLeft_iff _ hx hp _

include hx hp hw

theorem region_iff (u : P → ℝ) :
    (region xs ps ws F D T).Holds u ↔ fits F D T u := by
  simp only [region,Formula.Holds,Formula.holds_all,hw,true_implies,accept_iff,
    front_iff F hx hp,fits]

theorem reject_iff : (solve xs ps ws F D T).out = none ↔ ¬ ∃ u, fits F D T u := by
  simp only [(solve_spec xs ps ws F D T).1,extract_none hp,Formula.Sat,
    region_iff F D T hx hp hw]

theorem design_iff :
    (∃ u, fits F D T u) ↔ ∃ r, (solve xs ps ws F D T).out = some r ∧
      (∃! u, States r u) ∧ ∀ u, States r u → fits F D T u ∧
        ∀ i, IsAlgebraic ℚ (u i) := by
  have e := extract_exact hp (region xs ps ws F D T)
  simp only [Formula.Sat,region_iff F D T hx hp hw] at e
  rw [(solve_spec xs ps ws F D T).1]
  exact e

assert_kernel_only region_spec
assert_kernel_only solve_spec
assert_kernel_only front_iff
assert_kernel_only region_iff
assert_kernel_only reject_iff
assert_kernel_only design_iff

end TetraStereo.Combinatorics.Universal.Design
