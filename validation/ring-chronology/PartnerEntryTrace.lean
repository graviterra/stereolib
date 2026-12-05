import PartnerLocalPrefix

/-! Invert an actual atomic table entry, including its sibling slots,
back to the physical occurrence in the input directed component. -/
namespace PartnerEntryTrace
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule PartnerCutSpheres
open private children source cut from TetraStereo.Engine.RingAlkeneAuxiliary
open private readSide from PartnerComponentTotal
open private merge_hit from PartnerHalogenEntries

private theorem unmerge {ks : List CanonicalBranchKey} {addr lab d}
    (found : (addr,lab) ∈ (mergeCanonicalAtomicChildren ks).getD d []) :
    ∃ i k tail, ks[i]? = some k ∧ addr = i::tail ∧ (tail,lab) ∈ k.rule1a.getD d [] := by
  unfold mergeCanonicalAtomicChildren at found
  let h := canonicalChildLayerCount ks (·.rule1a)
  by_cases inside : d < h
  · change d < canonicalChildLayerCount ks (·.rule1a) at inside
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,inside,Option.map_some,Option.getD_some] at found
    obtain ⟨⟨k,i⟩,atSlot,mem⟩ := List.mem_flatMap.mp found
    obtain ⟨⟨tail,z⟩,child,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨i,k,tail,List.mk_mem_zipIdx_iff_getElem?.mp atSlot,rfl,child⟩
  · change ¬ d < canonicalChildLayerCount ks (·.rule1a) at inside
    simp [List.getD_eq_getElem?_getD,inside] at found

/-- Every returned atomic entry has a physical witness at its exact sphere,
and the source column records that witness at the very same sorted address. -/
theorem trace {m : RawMolecule} {fuel depth back t k} (read : readSide m fuel depth back t = some k)
    {d addr lab} (hit : (addr,lab) ∈ k.constitutional.rule1a.getD d []) :
    ∃ p, AtDepth t d p ∧ m.canonicalRule1aLabelAuthoritative? p = some lab ∧
      (addr,p) ∈ k.constitutional.sourceNodes.getD d [] := by
  induction fuel generalizing depth back t k d addr lab with
  | zero => contradiction
  | succ f ih =>
    obtain ⟨ks,reads,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨r,built,returned⟩ := Option.bind_eq_some_iff.mp rest
    cases returned
    unfold canonicalRootKeyAuthoritativeWithRule1b? at built
    obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    cases d with
    | zero =>
      change (addr,lab) ∈ [([],z)] at hit
      cases List.mem_singleton.mp hit
      exact ⟨source t,.here _,hz,List.mem_cons_self⟩
    | succ d =>
      let sorted := (sortCanonicalRule3Keys ks).map (·.constitutional)
      change (addr,lab) ∈ (mergeCanonicalAtomicChildren sorted).getD d [] at hit
      obtain ⟨i,k,tail,slot,rfl,member⟩ := unmerge hit
      have sortedMember := List.mem_of_getElem? slot
      obtain ⟨child,cm,eq⟩ := List.mem_map.mp (show k ∈ sorted from sortedMember)
      subst k
      obtain ⟨u,hu,ok⟩ := RingRetainedUnitPass.forOutput reads ((sortCanonicalRule3Keys_perm _).mem_iff.mp cm)
      obtain ⟨p,atD,label,entry⟩ := ih (show readSide m f (depth+1) (cut t u (some back)) u = some child from ok) member
      exact ⟨p,.down hu atD,label,merge_hit slot (·.sourceNodes) entry⟩

end PartnerEntryTrace
assert_kernel_only PartnerEntryTrace.trace
