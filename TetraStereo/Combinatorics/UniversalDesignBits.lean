import TetraStereo.Combinatorics.UniversalDesignTable
import TetraStereo.Combinatorics.UniversalBinaryOnline

/-!
# Compile the inverse problem once for all partially observed tables

Each entry has a positive bit and a negative bit. Zero leaves a word
unknown. The fixed projected formula is independent of the entries.
The theorem charges Boolean evaluation after projection. Construction
of the projected formula has a separate arithmetic RAM meter.
-/
namespace TetraStereo.Combinatorics.Universal.Design
open Choice.Orbit.Cut HexagonCage.Runtime Work Binary
variable {X P W : Type}

def digit : Option Bool → ℚ
  | none => 0
  | some true => 1
  | some false => -1

def value (T : Table W) (w : W) := digit (T w)
theorem width (T : Table W) (w : W) : (Fraction.encode (value T w)).width ≤ 1 := by
  unfold value
  cases T w with
  | none => decide
  | some b => cases b <;> decide

def matchBit (w : W) (f : Formula (P ⊕ W)) : Formula (P ⊕ W) :=
  let a := Expr.var (Sum.inr w)
  .and (.or (.le a 0) f) (.or (.le 0 a) f.not)

theorem matchBit_iff (w : W) (f : Formula P) (u : P → ℝ) (T : Table W) :
    (matchBit w (f.rename Sum.inl)).Holds (Sum.elim u fun i => (value T i : ℝ)) ↔
      ∀ b, T w = some b → (f.Holds u ↔ b = true) := by
  simp only [matchBit,Formula.Holds,Formula.holds_rename,Expr.eval,Sum.elim_inr]
  have e : (Sum.elim u (fun i => (value T i : ℝ))) ∘ Sum.inl = u := rfl
  rw [e]
  unfold value
  cases T w with
  | none => norm_num [digit]; constructor <;> intro he <;> cases he
  | some b => cases b <;> norm_num [digit]

variable [DecidableEq X] [DecidableEq P] [DecidableEq W]
  (xs : List X) (ps : List P) (ws : List W) (F : Family X P W)
  (D : Formula P) (T : Table W)

omit [DecidableEq W] in
def layout := (D.rename Sum.inl).and (.all ws fun w =>
  matchBit w ((front xs ps F w).rename Sum.inl))

def program := projectLeft ps ws (layout xs ps ws F D)

def compiler :=
  (((renameFM Sum.inl D).both
    (foldM .top Formula.and (fun w =>
      ((projectLeftM xs ps (F w)).next (renameFM Sum.inl)).localOp
        (matchBit w)) ws) Formula.and)).next (projectLeftM ps ws)

def compilerCost :=
  (formulaNodes D + cells ws (fun w =>
    projectLeftCost xs ps (F w) + formulaNodes (front xs ps F w) + 1 + 1) + 1) +
      projectLeftCost ps ws (layout xs ps ws F D) + 1

theorem compiler_spec :
    (compiler xs ps ws F D).out = program xs ps ws F D ∧
    (compiler xs ps ws F D).steps = compilerCost xs ps ws F D := by
  simp only [compiler,compilerCost,Meter.next,Meter.localOp,Meter.both,foldM_out,foldM_steps,
    projectLeftM_out,projectLeftM_steps,renameFM_out,renameFM_steps,program,layout,
    front,Formula.all,and_self]

def run := Binary.check (fun w => (Fraction.encode (value T w)).pad 1)
  (program xs ps ws F D)

variable {xs ps ws} (hx : ∀ i, i ∈ xs) (hp : ∀ i, i ∈ ps) (hw : ∀ i, i ∈ ws)
include hx hp hw

theorem run_spec :
    ((run xs ps ws F D T).out = true ↔ ∃ u, fits F D T u) ∧
    (run xs ps ws F D T).steps = gates 1 (program xs ps ws F D) ∧
    (run xs ps ws F D T).steps ≤ limit 1 (program xs ps ws F D) := by
  obtain ⟨out,cost⟩ := padded_rational (value T) (width T) (program xs ps ws F D)
  refine ⟨out.trans ?_,cost,cost.le.trans (gates_bound ..)⟩
  rw [program,projectLeft_iff _ hp hw]
  refine exists_congr fun u => ?_
  simp only [layout,Formula.Holds,Formula.holds_all,hw,true_implies,matchBit_iff,
    front_iff F hx hp,fits,Formula.holds_rename]
  rfl

assert_kernel_only compiler_spec
assert_kernel_only run_spec

end TetraStereo.Combinatorics.Universal.Design
