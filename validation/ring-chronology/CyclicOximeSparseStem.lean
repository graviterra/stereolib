import TetraStereo.Engine.RingCyclicOxime

namespace CyclicOximeSparseStem
open TetraStereo.OneCenter RawMolecule

abbrev Layer := List CanonicalAtomicEntry
abbrev Layers := List Layer

def atom (z : Nat) : Layer := [([],⟨z,1⟩)]

/-- Ordered child labels with their actual sibling addresses. -/
def row (labels : List Nat) : Layer := labels.zipIdx.map fun (z,i) => ([i],⟨z,1⟩)

def stem : Nat → Layers → Layers
  | 0, tip => tip
  | n+1, tip => row [6,1,1] :: (stem n tip).map (prefixCanonicalAtomicLayer 0)

/-- The attachment is sphere I. An exhausted list loses at the next sphere
if the competing branch still has a represented layer. -/
def firstAt (d : Nat) : Layers → Layers → Option (Nat × Ordering)
  | [], [] => none
  | [], _::_ => some (d,.lt)
  | _::_, [] => some (d,.gt)
  | x::xs,y::ys => match compareSparseCanonicalLayer compareCIPAtomicLabel x y with
    | .eq => firstAt (d+1) xs ys
    | o => some (d,o)

theorem firstAt_order (d : Nat) (xs ys : Layers) :
    ((firstAt d xs ys).map Prod.snd).getD .eq =
      compareSparseCanonicalLayers compareCIPAtomicLabel xs ys := by
  induction xs generalizing d ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      unfold compareSparseCanonicalLayers
      rw [List.compareLex_cons_cons]
      cases h : compareSparseCanonicalLayer compareCIPAtomicLabel x y <;>
        simp [firstAt,h,ih,compareSparseCanonicalLayers]

private theorem prefix_row (s : Nat) (xs ys : Layer) :
    compareSparseCanonicalLayer compareCIPAtomicLabel
      (prefixCanonicalAtomicLayer s xs) (prefixCanonicalAtomicLayer s ys) =
      compareSparseCanonicalLayer compareCIPAtomicLabel xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      change List.compareLex _ (_::_) (_::_) = List.compareLex _ (_::_) (_::_)
      rw [List.compareLex_cons_cons,List.compareLex_cons_cons]
      have entry : compareSparseCanonicalEntry compareCIPAtomicLabel
          (s::x.1,x.2) (s::y.1,y.2) = compareSparseCanonicalEntry compareCIPAtomicLabel x y := by
        simp [compareSparseCanonicalEntry,compareLex,Ordering.byKey,flip,compareCanonicalPath,List.compareLex_cons_cons]
      rw [entry]
      exact congrArg _ (ih ys)

private theorem prefix_scan (s d : Nat) (xs ys : Layers) :
    firstAt d (xs.map (prefixCanonicalAtomicLayer s)) (ys.map (prefixCanonicalAtomicLayer s)) =
    firstAt d xs ys := by
  induction xs generalizing d ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons,firstAt,prefix_row]
      split <;> first | rfl | exact ih _ _

/-- One common methylene advances the deciding sphere by one, preserving
the complete positional comparison at arbitrary depth. -/
theorem shared_methylene (d t k : Nat) (x y : Layers) :
    firstAt d (stem (t+1) x) (stem (k+1) y) = firstAt (d+1) (stem t x) (stem k y) := by
  change firstAt (d+1) _ _ = _
  exact prefix_scan ..

inductive Tip where | methyl | methine | quaternary deriving DecidableEq, Repr
def Tip.labels : Tip → List Nat
  | .methyl => [1,1,1]
  | .methine => [6,6,1]
  | .quaternary => [6,6,6]

def Tip.early (tip : Tip) : Ordering := if tip == .methyl then .lt else .gt

/-- A duplicate carbon ends the sparse table. No zero-valued layer is inserted. -/
theorem closure_frontier (d t k : Nat) (tip : Tip) (rest : Layers) :
    firstAt d (stem t (row tip.labels :: rest)) (stem k []) =
      some (d + min t k,if t < k then tip.early else .gt) := by
  induction t generalizing d k with
  | zero => cases k <;> cases tip <;> simp [stem,firstAt,Tip.early,Tip.labels,row] <;> rfl
  | succ t ih =>
    cases k with
    | zero => simp [stem,firstAt]
    | succ k =>
      rw [shared_methylene,ih]
      simp [Nat.add_comm,Nat.add_left_comm]

/-- The real outgoing imine carbon carries a nitrogen in slot zero. Other
children and every subsequent sphere may be arbitrary. -/
theorem real_frontier (d t k : Nat) (tip : Tip) (rest next : Layers) (later : Layer) :
    firstAt d (stem t (row tip.labels :: rest)) (stem k ((([0],⟨7,1⟩)::later)::next)) =
      some (d + min t k,if t < k then tip.early else .lt) := by
  induction t generalizing d k with
  | zero => cases k <;> cases tip <;> simp [stem,firstAt,Tip.early,Tip.labels,row] <;> rfl
  | succ t ih =>
    cases k with
    | zero => simp [stem,firstAt,row]; rfl
    | succ k =>
      rw [shared_methylene,ih]
      simp [Nat.add_comm,Nat.add_left_comm]

/-- Actual constitutional-key assembly at a carbon with carbon in slot
zero and two terminal hydrogens. Each deeper address gains precisely one zero. -/
theorem assemble_methylene {root c h j : CanonicalBranchKey} {rest : Layers}
    (r : root.rule1a = [atom 6]) (carbon : c.rule1a = atom 6 :: rest)
    (h₁ : h.rule1a = [atom 1]) (h₂ : j.rule1a = [atom 1]) :
    (assembleCanonicalBranchKey root [c,h,j]).rule1a = atom 6 :: stem 1 rest := by
  change root.rule1a ++ mergeCanonicalAtomicChildren [c,h,j] = _
  rw [r,mergeCanonicalAtomicChildren_eq_observed]
  simp only [List.map_cons,List.map_nil,carbon,h₁,h₂,List.singleton_append,List.cons.injEq,true_and]
  unfold mergeAtomicObserved
  simp only [List.foldl_cons,List.foldl_nil,List.length_cons,List.length_nil,Nat.zero_max,
    Nat.max_eq_left (by omega : 1 ≤ rest.length+1)]
  apply List.ext_getElem (by simp [stem])
  intro i hi hj
  cases i with
  | zero => simp [atom,stem,row,List.zipIdx,prefixCanonicalAtomicLayer,List.getD_eq_getElem?_getD]
  | succ i =>
    have inside : i < rest.length := by simpa [stem] using hj
    simp [stem,List.zipIdx,prefixCanonicalAtomicLayer,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem inside]

end CyclicOximeSparseStem
assert_kernel_only CyclicOximeSparseStem.firstAt_order
assert_kernel_only CyclicOximeSparseStem.shared_methylene
assert_kernel_only CyclicOximeSparseStem.closure_frontier
assert_kernel_only CyclicOximeSparseStem.real_frontier
assert_kernel_only CyclicOximeSparseStem.assemble_methylene
