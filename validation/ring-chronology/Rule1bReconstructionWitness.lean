import Rule1bReconstructedRoots

namespace Rule1bReconstructionWitness
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open TetraStereo.Examples.BlueBookRingDuplicate (molecule)
open Rule1bReconstructedRoots (Reading readAt?)
open private source from TetraStereo.Engine.RingAlkeneAuxiliary
open private restoreForest from TetraStereo.Engine.RingDonorCentroid
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- The two metrics use the same incidence cuts at C-1. A new construction
at C-1 itself gives the comparison used for the fresh-root control. -/
def both? (r : Nat) (path : List Nat) : Option (Reading × Reading) := do
  let v ← coreTree? molecule r []
  return (← readAt? molecule r v path .construction, ← readAt? molecule r v path .auxiliary)

elab "rootView%" r:num : term => do
  let some t := coreTree? molecule r.getNat [] | throwError "root unavailable"
  match Lean.Parser.runParserCategory (← Lean.getEnv) `term (reprStr t) with
  | .error msg => throwError "{msg}"
  | .ok stx => Lean.Elab.Term.elabTerm stx none

private def three : CanonicalSourceTree := rootView% 3
private def eleven : CanonicalSourceTree := rootView% 11

private theorem constructed (r : Nat) (real : r < molecule.atomCount) : coreTree? molecule r [] =
    RingCoreCopies.occurrenceTree? molecule (molecule.atomCount+2) (canonicalCenterRoot r) := by
  have admitted : molecule.admissible? = true := by decide +kernel
  simp [coreTree?,real,RingRecordAdmission.from_bonds molecule rfl,admitted]

private def expanded (m : RawMolecule) (fuel : Nat) (t : CanonicalSourceTree) : Bool :=
  RingCoreCopies.occurrenceTree? m fuel (source t) == some t

private theorem children_checked {m fuel} (ts : List CanonicalSourceTree)
    (ok : ts.all (expanded m fuel) = true) :
    (ts.map source).mapM (RingCoreCopies.occurrenceTree? m fuel) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have h : RingCoreCopies.occurrenceTree? m fuel (source t) = some t := beq_iff_eq.mp ok.1
    simp [h,ih ok.2]

private theorem fork {m : RawMolecule} {fuel : Nat} {n : CanonicalBranchNode} {cs : CanonicalSourceForest}
    (head : m.canonicalChildren n = cs.toList.map source)
    (rest : cs.toList.all (expanded m fuel) = true) :
    expanded m (fuel+1) (.node n cs) = true := by
  apply beq_iff_eq.mpr
  change RingCoreCopies.occurrenceTree? m (fuel+1) n = some (.node n cs)
  simp [RingCoreCopies.occurrenceTree?,head,children_checked _ rest,restoreForest]

private theorem cons_ok {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (a : p x = true) (b : xs.all p = true) : (x :: xs).all p = true := by simp [a,b]

macro "checkFork" : tactic => `(tactic|
  (apply fork
   · decide +kernel
   · repeat' (apply cons_ok; · decide +kernel)
     rfl))

private theorem tree3 : coreTree? molecule 3 [] = some three := by
  rw [constructed 3 (by decide)]
  change RingCoreCopies.occurrenceTree? molecule 70 (source three) = some three
  apply beq_iff_eq.mp
  change expanded molecule 70 three = true
  apply fork
  · decide +kernel
  · repeat' (apply cons_ok; · checkFork)
    rfl

private theorem tree11 : coreTree? molecule 11 [] = some eleven := by
  rw [constructed 11 (by decide)]
  change RingCoreCopies.occurrenceTree? molecule 70 (source eleven) = some eleven
  apply beq_iff_eq.mp
  change expanded molecule 70 eleven = true
  apply fork
  · decide +kernel
  · repeat' (apply cons_ok; · checkFork)
    rfl

private theorem compose {r path v a b} (tree : coreTree? molecule r [] = some v)
    (x : readAt? molecule r v path .construction = some a)
    (y : readAt? molecule r v path .auxiliary = some b) : both? r path = some (a,b) := by
  simp [both?,tree,x,y]

theorem new_at_one : both? 1 [] = some (⟨.rule1b,.S⟩,⟨.rule1b,.S⟩) :=
  compose Rule1bStagedTree.source_tree (by decide +kernel) (by decide +kernel)

theorem from_three : both? 3 [2,1] = some (⟨.rule1a,.R⟩,⟨.rule1a,.R⟩) :=
  compose tree3 (by decide +kernel) (by decide +kernel)

theorem from_eleven : both? 11 [10,1] = some (⟨.rule1b,.R⟩,⟨.rule1b,.S⟩) :=
  compose tree11 (by decide +kernel) (by decide +kernel)

inductive Procedure where
  | construction | auxiliary | rebuild
  deriving DecidableEq

private def observe (r : Nat) (path : List Nat) (op : Procedure) : Option RS :=
  match op with
  | .construction => (both? r path).map (·.1.hand)
  | .auxiliary => (both? r path).map (·.2.hand)
  | .rebuild => (both? 1 []).map (·.1.hand)

/-- Together the two hands identify which procedure was used. Either
measurement alone admits two distinct procedures on this very molecule. -/
theorem discriminates :
    Function.Injective (fun op => (observe 3 [2,1] op, observe 11 [10,1] op)) ∧
    ¬ Function.Injective (observe 3 [2,1]) ∧ ¬ Function.Injective (observe 11 [10,1]) := by
  constructor
  · intro a b eqn
    cases a <;> cases b <;> simp_all [observe,from_three,from_eleven,new_at_one]
  · constructor
    · intro inj
      have bad := inj (a₁ := .construction) (a₂ := .auxiliary) (by simp [observe,from_three])
      cases bad
    · intro inj
      have bad := inj (a₁ := .auxiliary) (a₂ := .rebuild) (by simp [observe,from_eleven,new_at_one])
      cases bad

end Rule1bReconstructionWitness
assert_kernel_only Rule1bReconstructionWitness.new_at_one
assert_kernel_only Rule1bReconstructionWitness.from_three
assert_kernel_only Rule1bReconstructionWitness.from_eleven
assert_kernel_only Rule1bReconstructionWitness.discriminates
