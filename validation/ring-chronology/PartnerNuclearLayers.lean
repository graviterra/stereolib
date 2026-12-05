import PartnerLocalPrefix

/-! Compare the two donor readers on a cut tree whose Rule 1a labels are nuclear charges. -/
namespace PartnerNuclearLayers
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open private source children cut forwardTree forwardForest from TetraStereo.Engine.RingAlkeneAuxiliary
open private assemble leaf from TetraStereo.Engine.RingAlkeneLocality
open private before stack singleton project project_mapM root_projection assemble_projection
  from TetraStereo.Engine.RingRationalLigand
open private readSide from PartnerComponentTotal
open private sorted_tables from PartnerLocalPrefix

/-- Each occurrence, including each terminal copy, has its physical atom's charge label. -/
inductive Nuclear (m : RawMolecule) : CanonicalSourceTree → Prop where
  | node {p cs} (label : (m.canonicalRule1aLabelAuthoritative? p).map canonicalLabelValue =
      some (m.atomZAt p.atom : ℚ)) (descend : ∀ u ∈ cs.toList, Nuclear m u) :
      Nuclear m (.node p cs)

private abbrev cmp := compareSparseCanonicalLayers compareCIPAtomicLabel
private abbrev proj := mapCanonicalAtomicLayers

private theorem sort_projection (xs : List RingAlkeneLocality.Layers) :
    (sortDescBy (fun a b => cmp a b != .lt) xs).map proj = (xs.map proj).insertionSort before := by
  have ins (x : RingAlkeneLocality.Layers) (ys : List RingAlkeneLocality.Layers) :
      (insertDescBy (fun a b => cmp a b != .lt) x ys).map proj =
        (ys.map proj).orderedInsert before (proj x) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [insertDescBy,List.map_cons,List.orderedInsert_cons,before,proj,compare_projection] at *
      have ge (o : Ordering) : (o != .lt) = o.isGE := by cases o <;> rfl
      simp only [cmp,ge] at *
      split <;> simp_all
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sortDescBy,List.map_cons,List.insertionSort_cons,ins,ih]

private theorem assemble_layers (z : Nat) (xs : List RingAlkeneLocality.Layers) :
    proj (assemble z xs) = stack z (xs.map proj) := by
  let sorted := sortDescBy (fun a b => cmp a b != .lt) xs
  let pack (k : RingAlkeneLocality.Layers) : CanonicalBranchKey :=
    { rule1a := k, rule1b := [], rule2 := [], realAtoms := [], complete := true }
  have merge := mapCanonicalAtomicLayers_mergeCanonicalAtomicChildren (sorted.map pack)
  rw [mergeCanonicalAtomicChildren_eq_observed] at merge
  simp only [List.map_map,Function.comp_def,pack] at merge
  change proj (leaf z ++ mergeAtomicObserved sorted) = singleton _ ++ _
  unfold proj mapCanonicalAtomicLayers
  rw [List.map_append]
  congr 1
  · change (leaf z).map mapCanonicalAtomicLayer = [[([], (z : ℚ))]]
    simp [leaf,mapCanonicalAtomicLayer,canonicalAtomicEntryValue,canonicalLabelValue,
      CIPAtomicLabel.effectiveDenominator]
  · change proj (mergeAtomicObserved sorted) = mergeAtomicValueObserved ((xs.map proj).insertionSort before)
    rw [← sort_projection]
    simpa using merge

private theorem forward_children (cs : CanonicalSourceForest) :
    forwardForest cs = cs.toList.map forwardTree := by
  cases cs with
  | nil => rfl
  | cons t ts => simp [forwardForest,CanonicalSourceForest.toList,forward_children ts]
termination_by sizeOf cs

/-- At the component reader's own fuel, the nuclear sorter sees its complete addressed
Rule 1a table. This includes the child sort at every sphere and the cut back toward the focus. -/
theorem component_layers {m : RawMolecule} {fuel depth back t k}
    (labels : Nuclear m t) (read : readSide m fuel depth back t = some k) :
    proj (RingAlkeneLocality.atomicLayers m fuel (forwardTree t)) = PartnerLocalPrefix.table k := by
  induction fuel generalizing depth back t k with
  | zero => contradiction
  | succ f ih =>
    obtain ⟨p,cs⟩ := t
    obtain ⟨hl,hc⟩ := labels
    obtain ⟨ks,reads,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨r,built,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨z,hz,root⟩ := root_projection built
    change (m.canonicalRule1aLabelAuthoritative? p).map canonicalLabelValue = some z at hz
    rw [hl] at hz
    cases hz
    let value := fun u => proj (RingAlkeneLocality.atomicLayers m f (forwardTree u))
    have kids := project_mapM PartnerLocalPrefix.table reads (g := fun u => some (value u))
      (fun u hu key h => congrArg some (ih (hc _ hu) (show readSide m f (depth+1) _ u = some key from h)))
    change cs.toList.mapM (fun u => some (value u)) = _ at kids
    have eq : cs.toList.map value = ks.map PartnerLocalPrefix.table := by
      have pureMap (xs : List CanonicalSourceTree) : xs.mapM (fun u => some (value u)) = some (xs.map value) := by
        induction xs with
        | nil => rfl
        | cons a xs ih => simp [List.mapM_cons,ih]
      exact Option.some.inj ((pureMap _).symm.trans kids)
    change proj (assemble (m.atomZAt p.atom) ((forwardForest cs).map _)) =
      project (assembleCanonicalBranchKey r _)
    rw [assemble_layers,forward_children,List.map_map,List.map_map,assemble_projection,root,List.map_map]
    change stack _ (cs.toList.map value) = [[([], (m.atomZAt p.atom : ℚ))]] ++ _
    rw [eq,stack,← sorted_tables]
    rfl

end PartnerNuclearLayers
assert_kernel_only PartnerNuclearLayers.component_layers
