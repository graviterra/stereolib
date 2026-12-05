import PartnerDonorHalogens
import TetraStereo.Engine.RingCoreDistance
import TetraStereo.OneCenter.CanonicalRule3SortInvariance

/-! Finite rational Rule 1a tables on the actual cut occurrence tree. -/
namespace PartnerLocalPrefix
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open private source children cut component? remoteDistance from TetraStereo.Engine.RingAlkeneAuxiliary
open private readSide from PartnerComponentTotal
open private RawMolecule.pairwise_sortCanonicalRule3Keys RawMolecule.descendingKey
  from TetraStereo.OneCenter.CanonicalRule3SortInvariance
open private before stack singleton project project_mapM root_projection assemble_projection
  instAntisymmTableBefore instTotalTableBefore instIsTransTableBefore from TetraStereo.Engine.RingRationalLigand
open private take_sort take_merge strict_take from TetraStereo.Engine.RingCoreDistance

abbrev table (k : CanonicalRule3Key) := mapCanonicalAtomicLayers k.constitutional.rule1a

private theorem sorted_tables (ks : List CanonicalRule3Key) :
    (sortCanonicalRule3Keys ks).map table = (ks.map table).insertionSort before := by
  letI : Std.Total before := instTotalTableBefore
  letI : IsTrans Table before := instIsTransTableBefore
  letI : Std.Antisymm before := instAntisymmTableBefore
  apply List.Perm.eq_of_pairwise' (r := before)
  · apply (RawMolecule.pairwise_sortCanonicalRule3Keys ks).map
    intro x y desc
    cases h : compareTable (table x) (table y) with
    | lt =>
      apply False.elim (desc ?_)
      change compareSparseCanonicalLayers compareRule1aValue (table x) (table y) = .lt at h
      simp [compareCanonicalRule3Keys,canonicalRule3Observable,compareCanonicalRule3Observable,
        compareConstitutionalObservable,Ordering.byKey,compareLex,h,table] at *
    | eq => simp [before,h]
    | gt => simp [before,h]
  · exact List.pairwise_insertionSort _ _
  · exact ((sortCanonicalRule3Keys_perm _).map _).trans (List.perm_insertionSort _ _).symm

/-- Observe at most h spheres. Zero needs no label. Each positive step only reads
the labels and child inventory physically visible within that horizon. -/
def observe? (m : RawMolecule) : Nat → CanonicalSourceTree → Option Table
  | 0,_ => some []
  | h+1,t => do
    let z ← (m.canonicalRule1aLabelAuthoritative? (source t)).map canonicalLabelValue
    if h = 0 then return singleton z
    let ts ← (children t).mapM (observe? m h)
    return stack z ts

/-- A complete component's addressed Rule 1a prefix is determined entirely by
the truncated, unordered, labelled tree. All later sorting tiebreaks disappear. -/
theorem prefix_of_component {m : RawMolecule} {f depth back t k} (read : readSide m f depth back t = some k)
    (h : Nat) : observe? m h t = some ((table k).take h) := by
  induction f generalizing depth back t k h with
  | zero => contradiction
  | succ f ih =>
    obtain ⟨ks,reads,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨r,built,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨z,hz,root⟩ := root_projection built
    have shape : table (assembleCanonicalRule3Key r none (sortCanonicalRule3Keys ks)) =
        stack z (ks.map table) := by
      unfold table assembleCanonicalRule3Key
      change project (assembleCanonicalBranchKey r _) = _
      rw [assemble_projection,root,List.map_map]
      exact congrArg (fun ts => singleton z ++ mergeAtomicValueObserved ts) (sorted_tables ks)
    rw [shape]
    cases h with
    | zero => rfl
    | succ h =>
      cases h with
      | zero => rw [observe?,hz]; rfl
      | succ h =>
        have kids : (children t).mapM (observe? m (h+1)) = some (ks.map (fun key => (table key).take (h+1))) :=
          project_mapM _ reads (fun u _ key hu => ih (show readSide m f (depth+1) (cut t u (some back)) u = some key from hu) _)
        rw [observe?,hz]
        simp only [bind,pure,Option.bind_some,Nat.add_one_ne_zero,↓reduceIte,kids]
        change some (stack z _) = some (_ :: (mergeAtomicValueObserved _).take (h+1))
        rw [take_merge,take_sort,List.map_map]
        rfl

/-- Any strict local ordering already decides the actual complete Rule 1a
comparison, with arbitrary unseen continuations of both components. -/
theorem local_decision {m m' : RawMolecule} {f f' d d' b b' t t' x y h tx ty}
    (rx : readSide m f d b t = some x) (ry : readSide m' f' d' b' t' = some y)
    (left : observe? m h t = some tx) (right : observe? m' h t' = some ty)
    (strict : compareTable tx ty ≠ .eq) :
    compareSparseCanonicalLayers compareCIPAtomicLabel x.constitutional.rule1a y.constitutional.rule1a =
      compareTable tx ty := by
  have a := Option.some.inj ((prefix_of_component rx h).symm.trans left)
  have b := Option.some.inj ((prefix_of_component ry h).symm.trans right)
  rw [← compare_projection,← a,← b]
  exact strict_take _ _ _ _ (by simpa only [a,b] using strict)

end PartnerLocalPrefix
assert_kernel_only PartnerLocalPrefix.prefix_of_component
assert_kernel_only PartnerLocalPrefix.local_decision
