import RingReturnItinerary

namespace RingReturnJunction
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies RingReturnWalk
open CyclicOximeOccurrenceStem CyclicOximeTerminalInventory
open private source children cut incidentAt? coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private tree_root from TetraStereo.Engine.RingRawForkExchange
open private child_tree from TetraStereo.Engine.RingInteriorCarbonRanks
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private at_step from RingReturnWalk
open private side? from CyclicOximeReturnOrientation

def selects (a : Nat) (n : CanonicalBranchNode) := !n.forcedLeaf && n.atom == a

/-- Inspecting one raw expansion determines exactly which built branches
can be followed. This applies also at a multiply bonded junction. -/
theorem filter_sources {m p t g} (built : occurrenceTree? m g p = some t) (id : Nat) :
    ((children t).filter (fun u => selects id (source u))).map source =
      (m.canonicalChildren p).filter (selects id) := by
  rw [← all_sources built,List.filter_map]
  rfl

theorem unique_child {m p t g a n} (built : occurrenceTree? m g p = some t)
    (localRead : (m.canonicalChildren p).filter (selects a) = [n]) :
    ∃ c fuel, (children t).filter (fun u => selects a (source u)) = [c] ∧
      source c = n ∧ occurrenceTree? m fuel n = some c := by
  have ids := (filter_sources built a).trans localRead
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at ids
  obtain ⟨c,_,list,sc,rfl⟩ := ids
  have mem : c ∈ (children t).filter (fun u => selects a (source u)) := list ▸ List.mem_cons_self
  obtain ⟨g,_,b⟩ := child_tree built (List.mem_filter.mp mem).1
  exact ⟨c,g,list,sc,sc ▸ b⟩

/-- Follow a methylene walk until it reaches a real junction. Retain the
original build at that junction and the identity of the incoming cut.
This allows a second walk to continue in this same occurrence tree. -/
theorem arrive {m p itinerary last} (w : Walk m p itinerary last) (realEnd : last.provenance = .realAtom)
    {g t back} (built : occurrenceTree? m g p = some t)
    (prev : (source back).atom = p.parent) (liveBack : (source back).provenance = .realAtom) :
    ∃ tip returned fuel, occurrenceTree? m fuel last = some tip ∧
      (source returned).atom = last.parent ∧ (source returned).provenance = .realAtom ∧
      incidentAt? itinerary (some back) t = some (returned :: children tip) := by
  induction w generalizing g t back with
  | stop kind z => exact ⟨t,back,g,built,prev,liveBack,rfl⟩
  | @step p rest last next h j live z noSelf bonds one two hBonds jBonds tail ih =>
    obtain ⟨c,H,J,cg,order,sc,cb,hs,js,_,_⟩ := at_step built live noSelf bonds one two hBonds jBonds
    have facts : (nextNode p next).provenance = .realAtom ∧ m.atomZAt next = 6 := by
      cases tail <;> exact ⟨by assumption,by assumption⟩
    let pred := fun u => selects next (source u)
    have pick : pred c = true := by simp [pred,selects,sc,CanonicalBranchNode.forcedLeaf,facts.1]; rfl
    have noH : h ≠ next := by intro e; rw [e,facts.2] at one; contradiction
    have noJ : j ≠ next := by intro e; rw [e,facts.2] at two; contradiction
    have skipH : pred H = false := by simp [pred,selects,hs,noH]
    have skipJ : pred J = false := by simp [pred,selects,js,noJ]
    have filtered := order.filter pred
    rw [show [c,H,J].filter pred = [c] by simp [pick,skipH,skipJ]] at filtered
    have cutSource : source (cut t c (some back)) = p := by
      change source t = p
      exact tree_root built
    obtain ⟨tip,ret,f,b,pr,lr,inc⟩ := ih realEnd cb (back := cut t c (some back))
      (congrArg CanonicalBranchNode.atom cutSource)
      ((congrArg CanonicalBranchNode.provenance cutSource).trans live)
    have only : (children t).filter pred = [c] := List.perm_singleton.mp filtered
    dsimp only [pred,selects] at only
    exact ⟨tip,ret,f,b,pr,lr,by simpa only [incidentAt?,only] using inc⟩

/-- Combine the reverse cut and its forward tree on the same incidence.
The incoming ray and the new root of the outgoing walk share the actual
junction, independently of the numerical labels of the physical atoms. -/
theorem joined {m p itinerary last} (w : Walk m p itinerary last) (realEnd : last.provenance = .realAtom)
    {g t back k initial} (built : occurrenceTree? m g p = some t) (incoming : Path m k back initial)
    (prev : (source back).atom = p.parent) (liveBack : (source back).provenance = .realAtom) :
    ∃ tip returned fuel, occurrenceTree? m fuel last = some tip ∧
      (source returned).atom = last.parent ∧ (source returned).provenance = .realAtom ∧
      incidentAt? itinerary (some back) t = some (returned :: children tip) ∧
      Path m (k+itinerary.length) returned initial := by
  obtain ⟨tip,r,f,b,pr,real,inc⟩ := arrive w realEnd built prev liveBack
  obtain ⟨_,r',_,inc',sp⟩ := RingReturnWalk.reverse w realEnd built incoming
  have same := (List.cons.inj (Option.some.inj (inc.symm.trans inc'))).1
  exact ⟨tip,r,f,b,pr,real,inc,same ▸ sp⟩

end RingReturnJunction
assert_kernel_only RingReturnJunction.joined
