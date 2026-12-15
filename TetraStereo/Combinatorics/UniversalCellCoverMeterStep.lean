import TetraStereo.Combinatorics.UniversalCellGraphMeter
import TetraStereo.Combinatorics.UniversalCellProfileMeter
import TetraStereo.Combinatorics.UniversalCellCover

/-!
# Cost of projecting and lifting a coordinate

Store the derivative list once and build each profile once. The projection
is paid on every profile, even if impossible. The recursive result pays
two renamings for each lift and a traversal for concatenating outputs.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open HexagonCage.Runtime Work Cover

variable {α β σ : Type} [DecidableEq σ]

def dropM (r : σ) (v s : Formula (Option σ)) :=
  ((unitOp (v.and s)).next (eliminateM none)).next (renameFM (fun i => i.getD r))

def dropCost (v s : Formula (Option σ)) :=
  1 + stageCost none (v.and s) + 1 + formulaNodes (eliminate none (v.and s)) + 1

theorem dropM_steps (r : σ) (v s : Formula (Option σ)) :
    (dropM r v s).steps = dropCost v s := by
  simp only [dropM,Meter.next,unitOp,eliminateM_out,eliminateM_steps,renameFM_steps,dropCost]

variable [DecidableEq α] [DecidableEq β] (r : β) (i : α)

def raiseM (s : Formula (Option (Other i ⊕ β))) (g : Formula (Other i ⊕ β)) :=
  ((renameFM some g).localOp (fun h => h.and s)).next (renameFM (back i))

def raiseCost (s : Formula (Option (Other i ⊕ β))) (g : Formula (Other i ⊕ β)) :=
  formulaNodes g + 1 + formulaNodes ((g.rename some).and s) + 1

omit [DecidableEq α] [DecidableEq β] in
theorem raiseM_steps (s : Formula (Option (Other i ⊕ β))) (g : Formula (Other i ⊕ β)) :
    (raiseM i s g).steps = raiseCost i s g := by
  simp only [raiseM,Meter.next,Meter.localOp,renameFM_steps,renameFM_out,raiseCost]

variable (f : Formula (α ⊕ β))
  (lowerM : Formula (Other i ⊕ β) → Meter (List (Formula (Other i ⊕ β))))
  (lower : Formula (Other i ⊕ β) → List (Formula (Other i ⊕ β)))
  (lowerCost : Formula (Other i ⊕ β) → ℕ)

def expandCellsM : Meter (List (Formula (α ⊕ β))) :=
  (renameFM (front i) f).next fun v =>
  (towerM v).next fun es =>
  ((countM es).next wordsM).next fun ws =>
  concatMap ws fun w =>
  (profileM es w).next fun s =>
    ((dropM (.inr r) v s).next lowerM).next fun cs => emit cs (raiseM i s)

def expandCost :=
  let v := f.rename (front i)
  let es := tower v
  formulaNodes f + (towerCost v + (es.length+1 + wordsCost es.length + 1 +
    cells (words es.length) (fun w =>
      let s := profile es w
      let u := foot (.inr r) v w
      profileCost es w + (dropCost v s + lowerCost u + 1 +
        cells (lower u) (raiseCost i s) + 1) + 1 + (lower u).length) + 1) + 1) + 1

theorem expandCellsM_out (ho : ∀ u, (lowerM u).out = lower u) :
    (expandCellsM r i f lowerM).out = expandCells r i f lower := by
  simp only [expandCellsM,Meter.next,renameFM_out,towerM_out,countM_out,wordsM_out,
    concatMap,profileM_out,dropM,unitOp,eliminateM_out,ho,emit,raiseM,Meter.localOp]
  rfl

theorem expandCellsM_steps (ho : ∀ u, (lowerM u).out = lower u)
    (hs : ∀ u, (lowerM u).steps = lowerCost u) :
    (expandCellsM r i f lowerM).steps = expandCost r i f lower lowerCost := by
  have hd (v s : Formula (Option (Other i ⊕ β))) :
      (dropM (.inr r) v s).out =
        (eliminate none (v.and s)).rename (fun j => j.getD (.inr r)) := by
    simp only [dropM,Meter.next,unitOp,eliminateM_out,renameFM_out]
  simp only [expandCellsM,Meter.next,renameFM_out,renameFM_steps,towerM_out,towerM_steps,
    countM_out,countM_steps,wordsM_out,wordsM_steps,concatMap,profileM_out,profileM_steps,
    dropM_steps,hd,ho,hs,emit,raiseM_steps,List.length_map]
  rfl

assert_kernel_only dropM_steps
assert_kernel_only raiseM_steps
assert_kernel_only expandCellsM_out
assert_kernel_only expandCellsM_steps
end TetraStereo.Combinatorics.Universal.Cell
