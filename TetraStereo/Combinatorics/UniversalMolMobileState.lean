import TetraStereo.Combinatorics.UniversalMolMobileValid

/-! # The graph, opening slot and written rows after each bracket atom -/
namespace TetraStereo.Combinatorics.UniversalStereo.Mobile
open OneCenter

def path (k : ℕ) : ParseState :=
  { atoms := List.replicate (k+2) nh
    bonds := ⟨0,0,.unspecified⟩ :: chain (k+1)
    order := [0,1] :: (mid k ++ [[k]])
    current? := some (k+1)
    rings := [⟨1,0,none,0,0⟩]
    introductionPredecessors := parents (k+1) }

def closed (k : ℕ) : ParseState :=
  { atoms := (cycle k).atoms
    bonds := (cycle k).bonds
    order := (cycle k).neighborOrder
    current? := some (k+1)
    introductionPredecessors := (cycle k).introductionPredecessors }

theorem changeRow (us vs : List (List ℕ)) (r : List ℕ) (i j : ℕ) (h : us.length = i) :
    ParseState.noteOrder (us ++ r :: vs) i j = us ++ (r ++ [j]) :: vs := by
  simp [ParseState.noteOrder,List.getD_eq_getElem?_getD,
    List.set_append_right _ _ (le_of_eq h),h]

theorem grow (k : ℕ) :
    ParseState.noteOrder (ParseState.noteOrder
      (([0,1] :: (mid k ++ [[k]])) ++ [[]]) (k+1) (k+2)) (k+2) (k+1) =
      [0,1] :: (mid (k+1) ++ [[k+1]]) := by
  have h : mid (k+1) = mid k ++ [[k,k+2]] := by simp [mid,List.range_succ]
  have l : ([0,1] :: mid k).length = k+1 := by simp [mid]
  have l' : (([0,1] :: mid k) ++ [[k,k+2]]).length = k+2 := by simp [mid]
  rw [h]
  change ParseState.noteOrder (ParseState.noteOrder
    ((([0,1] :: mid k) ++ [[k]]) ++ [[]]) _ _) _ _ = _
  rw [List.append_assoc,show [[k]] ++ [[]] = [[k],[]] from rfl,changeRow _ _ _ _ _ l]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using changeRow _ [] [] _ (k+1) l'

theorem advance (k : ℕ) : (path k).addAtom nh = path (k+1) := by
  have ph : (parents (k+1)).length = k+2 := by simp [parents]
  have next : parents (k+2) = parents (k+1) ++ [some (k+1)] := by
    simp [parents,List.range_succ]
  have at1 : listGet? (List.replicate (k+2) nh ++ [nh]) (k+1) = some nh := by
    rw [← List.replicate_succ']; exact lookup _ _ (by omega)
  have at2 : listGet? (List.replicate (k+2) nh ++ [nh]) (k+2) = some nh := by
    rw [← List.replicate_succ']; exact lookup _ _ (by omega)
  have h : List.replicate (k+3) nh = List.replicate (k+2) nh ++ [nh] := List.replicate_succ'
  simp only [path,ParseState.addAtom,ParseState.nextAtomId,ParseState.addBond,
    ParseState.molecule,RawMolecule.atomAt?,List.length_replicate,ph,ite_true,at1,at2,grow,
    next,h,chain_step (k+1)]
  rfl

theorem finish (k : ℕ) : (path k).handleRingDigit 1 = .ok (closed k) := by
  have kind : (path k).resolveRingBondKind ⟨1,0,none,0,0⟩ (k+1) = .ok .single := by
    simp only [ParseState.resolveRingBondKind,path,ParseState.molecule,RawMolecule.atomAt?,
      lookup (k+2) 0 (by omega),lookup (k+2) (k+1) (by omega)]
    rfl
  have found : (path k).findRing? 1 = some ⟨1,0,none,0,0⟩ := rfl
  have cur : (path k).current? = some (k+1) := rfl
  have order : ParseState.noteOrder ([k+1,1] :: (mid k ++ [[k]])) (k+1) 0 =
      [k+1,1] :: (mid k ++ [[k,0]]) :=
    changeRow ([k+1,1] :: mid k) [] [k] _ _ (by simp [mid])
  simp only [ParseState.handleRingDigit,cur,found,kind]
  change (Except.ok {closed k with order := ParseState.noteOrder ([k+1,1] :: (mid k ++ [[k]])) (k+1) 0} : Except ParserError ParseState) = _
  rw [order]
  rfl

theorem finalized (k : ℕ) (pos : 0 < k) :
    finalizeParseState (closed k) = .ok (cycle k) := by
  have m : (closed k).molecule = cycle k := rfl
  simp only [finalizeParseState,m,stable,(cycle k).admissible?_eq_true_iff.mpr (admissible k pos)]
  rfl

assert_kernel_only grow
assert_kernel_only advance
assert_kernel_only finish
assert_kernel_only finalized
end TetraStereo.Combinatorics.UniversalStereo.Mobile
