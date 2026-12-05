import PartnerCopyForks

/-! Signed transmission of a carbon-copy multiplicity through equally long
methylene chains in directed donor components. -/
namespace PartnerCopyCorridor
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand PartnerLocalPrefix
open PartnerCopyForks
open private source children from TetraStereo.Engine.RingAlkeneAuxiliary
open private before stack instAntisymmTableBefore instTotalTableBefore instIsTransTableBefore
  from TetraStereo.Engine.RingRationalLigand
open private mapM_perm from TetraStereo.Engine.RingActivePairs
open private forkTable from PartnerCopyForks
open private readSide from PartnerComponentTotal

private abbrev Row := List (List Nat × ℚ)
private def atom (z : ℚ) : Row := [([],z)]
private def spacer : Row := [([0],6),([1],1),([2],1)]
private def tip (p : List Nat) (suppressed : Bool) : Row :=
  [(p++[0],6),(p++[1],6)] ++ (if suppressed then [] else [(p++[2],6)])

private def tailRows : Nat → Bool → Table
  | 0,s => [tip [] s]
  | k+1,s => spacer :: (tailRows k s).map (prefixCanonicalAtomicValueLayer 0)

private theorem common (k : Nat) : ∃ xs : Table, xs.length = k+1 ∧ ∀ s,
    atom 6 :: tailRows k s = xs ++ [tip (List.replicate k 0) s] := by
  induction k with
  | zero => exact ⟨[atom 6],rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨xs,len,both⟩ := ih
    cases xs with
    | nil => simp at len
    | cons head rest =>
      have shaped (s) := (List.cons.inj (both s)).2
      refine ⟨atom 6 :: spacer :: rest.map (prefixCanonicalAtomicValueLayer 0),by simp_all,?_⟩
      intro s
      cases s <;> simp [tailRows,shaped,tip,prefixCanonicalAtomicValueLayer,List.replicate_succ]

private theorem stack_perm {x : ℚ} {a b : List Table} (p : a.Perm b) : stack x a = stack x b := by
  letI : Std.Total before := instTotalTableBefore
  letI : IsTrans Table before := instIsTransTableBefore
  letI : Std.Antisymm before := instAntisymmTableBefore
  have eq : a.insertionSort before = b.insertionSort before := List.Perm.eq_of_pairwise'
    (r := before) (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
    ((List.perm_insertionSort _ _).trans (p.trans (List.perm_insertionSort _ _).symm))
  simp [stack,eq]

private theorem carbon_spacer (rs : Table) :
    stack 6 [atom 6 :: rs,[atom 1],[atom 1]] =
      atom 6 :: spacer :: rs.map (prefixCanonicalAtomicValueLayer 0) := by
  have first : before (atom 6 :: rs) [atom 1] := by
    unfold before compareTable compareSparseCanonicalLayers
    rw [List.compareLex_cons_cons]
    have row : compareSparseCanonicalLayer compareRule1aValue (atom 6) (atom 1) = .gt := by decide
    rw [row]; rfl
  have hh : before [atom 1] [atom 1] := by decide
  unfold stack
  simp only [List.insertionSort_cons,List.insertionSort_nil,List.orderedInsert_nil,
    List.orderedInsert_cons_of_le before _ hh,List.orderedInsert_cons_of_le before _ first]
  change atom 6 :: _ = atom 6 :: _
  congr 1
  unfold mergeAtomicValueObserved
  simp only [List.foldl_cons,List.foldl_nil,List.length_cons,List.length_nil,Nat.zero_add,
    Nat.zero_max,show max (rs.length+1) 1 = rs.length+1 by omega,List.zipIdx,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    cases i with
    | zero => simp [atom,spacer,prefixCanonicalAtomicValueLayer]
    | succ j =>
      have small : j < rs.length := by simpa using hj
      simp [List.getD_eq_getElem?_getD,small,prefixCanonicalAtomicValueLayer]

private abbrev Label (m : RawMolecule) (t : CanonicalSourceTree) (z : Nat) :=
  m.canonicalRule1aLabelAuthoritative? (source t) = some ⟨z,1⟩

/-- Each unranked spacer has one continuing component and two terminal hydrogens. -/
inductive Corridor (m : RawMolecule) : Nat → CanonicalSourceTree → CanonicalSourceTree → Prop where
  | atFork (t) : Corridor m 0 t t
  | spacer {k t a h j fork} (carbon : Label m t 6) (layout : (children t).Perm [a,h,j])
      (chain : Corridor m k a fork)
      (hOne : Label m h 1) (hEnd : children h = []) (jOne : Label m j 1) (jEnd : children j = []) :
      Corridor m (k+1) t fork

private theorem hydrogen {m t} (one : Label m t 1) (ends : children t = []) (h : Nat) :
    observe? m (h+1) t = some [atom 1] := by
  cases h <;> simp [observe?,one,ends,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator] <;> rfl

private theorem read_corridor {m k t f s} (chain : Corridor m k t f)
    (fork : observe? m 2 f = some (forkTable s)) :
    observe? m (k+2) t = some (atom 6 :: tailRows k s) := by
  induction chain with
  | atFork => cases s <;> exact fork
  | @spacer k t a h j f carbon layout _ hOne hEnd jOne jEnd ih =>
    let obs := observe? m (k+2)
    have triple : [a,h,j].mapM obs = some [atom 6 :: tailRows k s,[atom 1],[atom 1]] := by
      simp [obs,List.mapM_cons,ih fork,hydrogen hOne hEnd,hydrogen jOne jEnd]
    obtain ⟨tables,read,perm⟩ := mapM_perm layout triple
    rw [observe?]
    simp [carbon,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator,obs] at read ⊢
    rw [read]
    exact congrArg some ((stack_perm perm).trans (carbon_spacer _))

private theorem tip_order (p : List Nat) : compareSparseCanonicalLayer compareRule1aValue (tip p false) (tip p true) = .gt ∧
    compareSparseCanonicalLayer compareRule1aValue (tip p true) (tip p false) = .lt := by
  simp [tip,compareSparseCanonicalLayer,List.compareLex_cons_cons,compareSparseCanonicalEntry_samePath,
    (compareRule1aValue_eq_iff 6 6).2 rfl,List.compareLex]

private theorem skip_rows (xs ys zs : Table) : compareTable (xs++ys) (xs++zs) = compareTable ys zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have self : compareSparseCanonicalLayer compareRule1aValue x x = .eq :=
      by
        induction x with
        | nil => rfl
        | cons e xs ih =>
          obtain ⟨p,v⟩ := e
          unfold compareSparseCanonicalLayer at ih ⊢
          simp [List.compareLex_cons_cons,compareSparseCanonicalEntry_samePath,(compareRule1aValue_eq_iff v v).2 rfl,ih]
    unfold compareTable compareSparseCanonicalLayers at ih ⊢
    simp only [List.cons_append,List.compareLex_cons_cons,self,Ordering.then,ih]

/-- Under opposite treatments, all rows up to k+1 agree and sphere k+2
decides the complete production order, independently of both fork continuations. -/
theorem mismatch {m m' k t u a b s fuel fuel' depth depth' back back' ka kb}
    (left : Corridor m k t a) (right : Corridor m' k u b)
    (forkA : observe? m 2 a = some (forkTable s)) (forkB : observe? m' 2 b = some (forkTable (!s)))
    (readA : readSide m fuel depth back t = some ka) (readB : readSide m' fuel' depth' back' u = some kb) :
    (table ka).take (k+1) = (table kb).take (k+1) ∧
    compareTable ((table ka).take (k+2)) ((table kb).take (k+2)) = (if s then .lt else .gt) ∧
    compareSparseCanonicalLayers compareCIPAtomicLabel ka.constitutional.rule1a kb.constitutional.rule1a =
      (if s then .lt else .gt) := by
  have ra := read_corridor left forkA
  have rb := read_corridor right forkB
  obtain ⟨xs,len,shape⟩ := common k
  rw [shape] at ra rb
  have pa := Option.some.inj ((prefix_of_component readA _).symm.trans ra)
  have pb := Option.some.inj ((prefix_of_component readB _).symm.trans rb)
  have equal (q : Table) (r : Row) (shape : q.take (k+2) = xs ++ [r]) : q.take (k+1) = xs := by
    have eq := congrArg (List.take (k+1)) shape
    rw [List.take_take,Nat.min_eq_left (by omega : k+1 ≤ k+2)] at eq
    simpa [← len] using eq
  have sign : compareTable (xs ++ [tip (List.replicate k 0) s]) (xs ++ [tip (List.replicate k 0) (!s)]) =
      (if s then .lt else .gt) := by
    rw [skip_rows]
    cases s <;> simp [compareTable,compareSparseCanonicalLayers,List.compareLex_cons_cons,tip_order]
  refine ⟨(equal _ _ pa).trans (equal _ _ pb).symm,by rw [pa,pb,sign],?_⟩
  exact (local_decision readA readB ra rb (by rw [sign]; cases s <;> decide)).trans sign

end PartnerCopyCorridor
assert_kernel_only PartnerCopyCorridor.mismatch
