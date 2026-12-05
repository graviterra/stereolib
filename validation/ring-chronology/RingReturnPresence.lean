import RingReturnTerminal

namespace RingReturnPresence
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies
open CyclicOximeSparseStem CyclicOximeOccurrenceStem
open private decompose root_layer leaf from RingReturnStem
open private terminal_carbon from CyclicOximeTerminalInventory
open private RingAlkeneAuxiliary.children RingAlkeneAuxiliary.source from TetraStereo.Engine.RingAlkeneAuxiliary
open private le_foldl_max from TetraStereo.OneCenter.LocalizedCumulativeChildShapeRecovery
open private extension from CyclicOximeAuxiliaryRanks

private theorem positive {m t k} (hit : rayKey? m t = some k) : 0 < k.rule1a.length := by
  obtain ⟨root,_,sorted,hr,_,_,rfl⟩ := decompose hit
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp hr
  cases out
  change 0 < ([_] ++ mergeCanonicalAtomicChildren sorted).length
  simp

private theorem branches {m t k rest} (read : rayKey? m t = some k) (z : labeled m t 6)
    (eqn : k.rule1a = atom 6 :: rest) :
    rest = [] ↔ RingAlkeneAuxiliary.children t = [] := by
  constructor
  · rintro rfl
    obtain ⟨root,keys,sorted,hr,built,hs,rfl⟩ := decompose read
    change root.rule1a ++ mergeCanonicalAtomicChildren sorted = _ at eqn
    rw [root_layer z hr] at eqn
    have empty : mergeCanonicalAtomicChildren sorted = [] := (List.cons.inj eqn).2
    by_cases rel : RingAlkeneAuxiliary.children t = []
    · exact rel
    exfalso
    have len := (CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ built).length_eq
    have perm := sortCanonicalKeys?_perm _ _ hs
    cases sorted with
    | nil => rw [← perm.length_eq] at len; exact rel (List.length_eq_zero_iff.mp len)
    | cons v vs =>
      obtain ⟨_,_,hit⟩ := RingRetainedUnitPass.forOutput built (perm.mem_iff.mp List.mem_cons_self)
      have first := positive hit
      have bound := le_foldl_max (fun v : CanonicalBranchKey => v.rule1a.length) vs v.rule1a.length
      have zero := congrArg List.length empty
      simp [mergeCanonicalAtomicChildren,canonicalChildLayerCount] at zero
      omega
  · intro noKids
    have h := leaf z noKids read
    rw [eqn] at h
    exact (List.cons.inj h).2

/-- In the sparse production reader, against a terminal carbon with no
children, strictly winning at sphere k+2 is equivalent to having any
represented child. The sign does not use the child's element or isotope. -/
theorem exactly_when {m k l r u v x y} (left : Path m k l u) (right : Path m k r v)
    (dead : RingAlkeneAuxiliary.children v = [])
    (lx : rayKey? m l = some x) (ry : rayKey? m r = some y) :
    firstAt 1 x.rule1a y.rule1a =
      (if (RingAlkeneAuxiliary.children u).isEmpty then none else some (k+2,.gt)) := by
  obtain ⟨tx,rs,hx,ex,rx⟩ := RingReturnStem.compiled left lx
  obtain ⟨ty,ds,hy,ey,dy⟩ := RingReturnStem.compiled right ry
  have nilD := (branches hy (terminal_carbon right) ey).mpr dead
  have nilL := branches hx (terminal_carbon left) ex
  subst ds
  rw [rx,dy]
  change firstAt 2 (stem k rs) (stem k []) = _
  cases rs with
  | nil =>
    have eqn := nilL.mp rfl
    rw [eqn]
    have same (d : Nat) (rows : Layers) : firstAt d rows rows = none := by
      induction rows generalizing d with
      | nil => rfl
      | cons a as ih =>
        have identical : compareSparseCanonicalLayer compareCIPAtomicLabel a a = .eq := by
          letI := TetraStereo.Examples.CanonicalBranchNaturality.compareCIPAtomicLabel_transCmp
          unfold compareSparseCanonicalLayer compareSparseCanonicalEntry compareCanonicalPath
          exact Std.ReflCmp.compare_self
        simp [firstAt,identical,ih]
    exact same ..
  | cons s ss =>
    have nonempty : RingAlkeneAuxiliary.children u ≠ [] := fun h => List.cons_ne_nil s ss (nilL.mpr h)
    simp [extension,List.isEmpty_eq_false_iff.mpr nonempty,Nat.add_comm]

end RingReturnPresence
assert_kernel_only RingReturnPresence.exactly_when
