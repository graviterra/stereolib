import TetraStereo.Combinatorics.UniversalContactSimpleSolve
import TetraStereo.Combinatorics.UniversalContactSafeFull

/-!
# Feasibility and motion on exactly the same compiled geometry

For typed input the index list is regenerated in the meter. The theorems
require no premise about the auxiliary list D.xs or the contact graph.
Compilation here specifies the meaning of the result. No external
polynomial solver is run or charged in either algorithm.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open HexagonCage.Runtime UniversalStereo Set

variable {n : ℕ} {E : Type} (D : Data (Fin n) E)

def indexed := { D with xs := List.finRange n }

theorem indexed_listed (hn : 0 < n) : D.indexed.Listed :=
  ⟨List.ne_nil_of_mem (List.mem_finRange (⟨0,hn⟩ : Fin n)),List.mem_finRange⟩

def fullSolveM : Meter (Option Bool) :=
  (tipIndicesM n).next fun xs =>
    (unitOp (decide (0 < n))).both ({ D with xs := xs }.simpleM) fun ok out =>
      if ok then out else none

theorem fullSolveM_steps : D.fullSolveM.steps = simpleCost n D.es.length + n + 4 := by
  simp only [fullSolveM,Meter.next,Meter.both,unitOp,tipIndicesM_steps,tipIndicesM_out,
    simpleM_steps,List.length_finRange]
  omega

theorem fullSolveM_out :
    D.fullSolveM.out = if 0 < n then D.indexed.simpleM.out else none := by
  simp only [fullSolveM,Meter.next,Meter.both,unitOp,tipIndicesM_out,decide_eq_true_eq,indexed]

theorem fullSolveM_none : D.fullSolveM.out = none ↔ ¬ (0 < n ∧ D.Valid) := by
  rw [fullSolveM_out]
  by_cases hn : 0 < n
  · rw [if_pos hn,simpleM_none (D.indexed_listed hn),and_iff_right hn]
    rfl
  simp [hn]

theorem fullSolveM_true :
    D.fullSolveM.out = some true ↔
      0 < n ∧ D.Valid ∧ (compile D.indexed.atoms D.indexed.constraints).Sat := by
  rw [fullSolveM_out]
  by_cases hn : 0 < n
  · rw [if_pos hn,simpleM_true (D.indexed_listed hn),and_iff_right hn,
      constraints_sat (D.indexed_listed hn)]
    rfl
  simp [hn]

theorem fullSolveM_false :
    D.fullSolveM.out = some false ↔
      0 < n ∧ D.Valid ∧ ¬ (compile D.indexed.atoms D.indexed.constraints).Sat := by
  have yes := fullSolveM_true D
  have bad := fullSolveM_none D
  cases e : D.fullSolveM.out with
  | none => grind
  | some x => cases x <;> grind

theorem indexed_region (hn : 0 < n) :
    {p | Realizes D.indexed.constraints p} = D.safeRegion :=
  Set.ext fun p => (realizes_iff (D.indexed_listed hn) p).trans and_comm

theorem fullPathM_constraints (p q : QSites (Fin n)) :
    (D.fullPathM p q).out = some true ↔ 0 < n ∧ D.Valid ∧
      JoinedIn {z | Realizes D.indexed.constraints z} (realSites p) (realSites q) := by
  rw [fullPathM_true]
  exact and_congr_right fun hn => by rw [D.indexed_region hn]

assert_kernel_only fullSolveM_steps
assert_kernel_only fullSolveM_none
assert_kernel_only fullSolveM_true
assert_kernel_only fullSolveM_false
assert_kernel_only indexed_region
assert_kernel_only fullPathM_constraints

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
