import CyclicOximeReturnOrientation

namespace RingReturnStem
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies
open CyclicOximeSparseStem CyclicOximeOccurrenceStem
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children from TetraStereo.Engine.RingAlkeneAuxiliary
open private le_foldl_max from TetraStereo.OneCenter.LocalizedCumulativeChildShapeRecovery
open private extension from CyclicOximeAuxiliaryRanks
open TetraStereo.UniversalProof.NativeRingRuntimeChildren (perm_three_cases)

private theorem forest_map (m : RawMolecule) (cs : CanonicalSourceForest) :
    forestKeys? m cs = cs.toList.mapM (rayKey? m) := by
  induction cs using CanonicalSourceForest.rec (motive_1 := fun _ => True) with
  | node => trivial
  | nil => rfl
  | cons t ts _ ih => simp [forestKeys?,CanonicalSourceForest.toList,List.mapM_cons,ih]

private theorem decompose {m t k} (hit : rayKey? m t = some k) :
    ∃ root keys sorted, m.canonicalRootKeyAuthoritative? (RingAlkeneAuxiliary.source t) true = some root ∧
      (RingAlkeneAuxiliary.children t).mapM (rayKey? m) = some keys ∧
      sortCanonicalKeys? keys = some sorted ∧ k = assembleCanonicalBranchKey root sorted := by
  cases t with
  | node n cs =>
    obtain ⟨root,hr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨keys,hk,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨sorted,hs,out⟩ := Option.bind_eq_some_iff.mp hit
    cases out
    exact ⟨_,_,_,hr,forest_map m cs ▸ hk,hs,rfl⟩

private theorem root_layer {m : RawMolecule} {t z k} (lab : labeled m t z)
    (hit : m.canonicalRootKeyAuthoritative? (RingAlkeneAuxiliary.source t) true = some k) :
    k.rule1a = [atom z] := by
  unfold canonicalRootKeyAuthoritative? at hit
  rw [lab] at hit
  cases hit
  rfl

private theorem leaf {m t z k} (lab : labeled m t z) (leaf : RingAlkeneAuxiliary.children t = [])
    (hit : rayKey? m t = some k) : k.rule1a = [atom z] := by
  obtain ⟨root,keys,sorted,hr,hk,hs,rfl⟩ := decompose hit
  rw [leaf] at hk
  cases hk; cases hs
  change root.rule1a ++ [] = _
  simpa using root_layer lab hr

private theorem sorted_step {root c h j : CanonicalBranchKey} {xs keys sorted}
    (base : root.rule1a = [atom 6]) (carbon : c.rule1a = atom 6 :: xs)
    (h₁ : h.rule1a = [atom 1]) (h₂ : j.rule1a = [atom 1])
    (perm : keys.Perm [c,h,j]) (ok : sortCanonicalKeys? keys = some sorted) :
    (assembleCanonicalBranchKey root sorted).rule1a = atom 6 :: stem 1 xs := by
  have ch : compareCanonicalBranchKeys? c h = some .gt := by simp only [compareCanonicalBranchKeys?,carbon,h₁]; rfl
  have cj : compareCanonicalBranchKeys? c j = some .gt := by simp only [compareCanonicalBranchKeys?,carbon,h₂]; rfl
  have hc : compareCanonicalBranchKeys? h c = some .lt := by simp only [compareCanonicalBranchKeys?,carbon,h₁]; rfl
  have jc : compareCanonicalBranchKeys? j c = some .lt := by simp only [compareCanonicalBranchKeys?,carbon,h₂]; rfl
  have hh : ∀ (a b : CanonicalBranchKey), compareCanonicalBranchKeys? a b = none ∨
      compareCanonicalBranchKeys? a b = some .lt ∨ compareCanonicalBranchKeys? a b = some .eq ∨
      compareCanonicalBranchKeys? a b = some .gt := by
    intro a b
    cases read : compareCanonicalBranchKeys? a b with
    | none => simp
    | some order => cases order <;> simp
  rcases perm_three_cases _ _ _ _ perm with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hh h j with hj|hj|hj|hj <;> rcases hh j h with jh|jh|jh|jh <;>
    simp [sortCanonicalKeys?,insertCanonicalKey?,ch,cj,hc,jc,hj,jh] at ok <;> subst sorted <;>
    first | exact assemble_methylene base carbon h₁ h₂ | exact assemble_methylene base carbon h₂ h₁

/-- The constitutional compiler propagates any computed terminal tail
through an unsorted occurrence path of arbitrary methylene length. -/
theorem compiled {m n t tip k} (sp : Path m n t tip) (hit : rayKey? m t = some k) :
    ∃ tk rest, rayKey? m tip = some tk ∧ tk.rule1a = atom 6 :: rest ∧
      k.rule1a = atom 6 :: stem n rest := by
  induction sp generalizing k with
  | stop tag =>
    obtain ⟨root,_,sorted,hr,_,_,eqn⟩ := decompose hit
    have hdr := root_layer tag hr
    refine ⟨k,mergeCanonicalAtomicChildren sorted,hit,?_,?_⟩ <;>
      rw [eqn] <;> change root.rule1a ++ _ = _ <;> rw [hdr] <;> rfl
  | @step n t c h j tip z perm hl jl child ih =>
    obtain ⟨root,keys,sorted,hr,hk,hs,rfl⟩ := decompose hit
    obtain ⟨_,oth,per⟩ := RawLocalizedActualConstructedKeyTransport.mapM_perm_of_perm (rayKey? m) perm hk
    simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at oth
    obtain ⟨ck,rc,_,⟨hk,rh,_,⟨jk,rj,_,rfl,rfl⟩,rfl⟩,rfl⟩ := oth
    obtain ⟨tk,rest,read,tipEq,ckEq⟩ := ih rc
    exact ⟨tk,rest,read,tipEq,sorted_step (root_layer z hr) ckEq
      (leaf hl.1 hl.2 rh) (leaf jl.1 jl.2 rj) per hs⟩

end RingReturnStem
assert_kernel_only RingReturnStem.compiled
