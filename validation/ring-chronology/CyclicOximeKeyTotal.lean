import RingReturnTerminal

namespace CyclicOximeKeyTotal
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCyclicOxime RingCoreCopies
open private compile? from TetraStereo.Engine.RingCyclicOxime

/-- The only possible conjugated edge is isolated when every written
double bond joins the same two atoms and every atom is neutral. -/
theorem isolated {m : RawMolecule} (p n : Nat) (well : m.WellFormed)
    (neutral : ∀ i a, m.atomAt? i = some a → a.charge = 0)
    (axis : ∀ b ∈ m.bonds, b.kind = .single ∨ (b.source = p ∧ b.target = n) ∨ (b.source = n ∧ b.target = p)) :
    m.localizedMancudeEdges = [] := by
  have vertex (v : Nat) (yes : m.localizedMancudeVertex v = true) : v = p ∨ v = n := by
    by_contra! away
    have count : m.incidentDoubleBondCount v = 0 := by
      apply congrArg List.length (a₂ := ([] : List RawBond))
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      rcases axis b hb with h|⟨s,t⟩|⟨s,t⟩ <;> simp_all [ParsedBondKind.order] <;> grind
    cases read : m.atomAt? v with
    | none => simp [localizedMancudeVertex,count,read] at yes
    | some a => simp [localizedMancudeVertex,count,read,neutral v a read] at yes
  let edges := m.localizedMancudeCandidateEdges
  have shape {e : Nat × Nat} (he : e ∈ edges) : (e = (p,n) ∨ e = (n,p)) ∧ e.1 ≠ e.2 := by
    obtain ⟨b,hb,emit⟩ := List.mem_filterMap.mp he
    change (if _ then some (b.source,b.target) else none) = some e at emit
    split at emit <;> try contradiction
    rename_i incl
    cases emit
    have nn := (well b hb).2.2
    simp only [Bool.and_eq_true] at incl
    obtain l|l := vertex _ incl.1.2 <;> obtain r|r := vertex _ incl.2 <;> simp_all
  unfold localizedMancudeEdges
  apply List.filter_eq_nil_iff.mpr
  intro e he
  have ⟨pair,distinct⟩ := shape he
  have blocked (b : Nat × Nat) (hb : b ∈ edges) :
      ((b.1 == e.1 && b.2 == e.2) || (b.1 == e.2 && b.2 == e.1)) = true := by
    rcases pair with rfl|rfl <;> rcases (shape hb).1 with rfl|rfl <;> simp
  have noStep (v : Nat) : edges.filterMap (fun b =>
      if ((b.1 == e.1 && b.2 == e.2) || (b.1 == e.2 && b.2 == e.1)) then none
      else if b.1 == v then some b.2 else if b.2 == v then some b.1 else none) = [] := by
    exact List.filterMap_eq_nil_iff.mpr (fun b hb => by simp [blocked b hb])
  change ¬ (reachableWithoutEdge e (edges.length+1) edges [e.1] [e.1]).contains e.2 = true
  simp only [reachableWithoutEdge,List.flatMap_cons,List.flatMap_nil,noStep,List.filter_nil,
    List.eraseDups_nil,List.append_nil]
  have exhausted (d) : reachableWithoutEdge e d edges [] [e.1] = [e.1] := by cases d <;> rfl
  simp [exhausted,Ne.symm distinct]

private theorem compile_isolated {m p n f} (hit : compile? m p n = some f) : m.localizedMancudeEdges = [] := by
  obtain ⟨_,ad,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,atoms,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,bonds,_⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard] at ad atoms bonds
  apply isolated p n ad.2.2.2.2.1.1
  · intro i a read
    rw [atomAt?,RingHydrogenCompletion.listGet?_eq_getElem?] at read
    exact (atoms a i (List.mk_mem_zipIdx_iff_getElem?.mpr read)).1
  · intro b hb
    specialize bonds b hb
    tauto

theorem raw_isolated {m i j f} (hit : frame? m i j = some f) : m.localizedMancudeEdges = [] := by
  unfold frame? at hit
  split at hit <;> exact compile_isolated hit

/-- Every finite source tree has a complete constitutional key whenever
all its possible source labels are defined. This includes cut and rerooted
components regardless of the occurrence histories or the child order. -/
theorem key_total {m : RawMolecule} (labels : ∀ n, (m.canonicalRule1aLabelAuthoritative? n).isSome)
    (t : CanonicalSourceTree) : ∃ k, rayKey? m t = some k ∧ k.complete = true := by
  induction t using CanonicalSourceTree.rec (motive_2 := fun cs =>
      ∃ ks, forestKeys? m cs = some ks ∧ ks.all (·.complete) = true) with
  | node n cs ih =>
    obtain ⟨ks,hs,full⟩ := ih
    obtain ⟨sorted,order⟩ := sortCanonicalKeys?_exists_of_all_complete ks full
    obtain ⟨label,defined⟩ := Option.isSome_iff_exists.mp (labels n)
    simp [rayKey?,canonicalRootKeyAuthoritative?,defined,hs,order,assembleCanonicalBranchKey]
  | nil => exact ⟨[],rfl,rfl⟩
  | cons t ts hT hTs =>
    obtain ⟨k,hk,ok⟩ := hT
    obtain ⟨ks,hks,oks⟩ := hTs
    exact ⟨k::ks,by simp [forestKeys?,hk,hks],by simp [ok,oks]⟩

theorem raw_key_total {m i j f} (hit : frame? m i j = some f) (t : CanonicalSourceTree) :
    ∃ k, rayKey? m t = some k ∧ k.complete = true := by
  apply key_total _ t
  intro n
  cases h : n.provenance <;> simp [canonicalRule1aLabelAuthoritative?,h,mancudeRule1aLabelAuthoritative?,
    raw_isolated hit,containsUndirectedEdge]

end CyclicOximeKeyTotal
assert_kernel_only CyclicOximeKeyTotal.raw_isolated
assert_kernel_only CyclicOximeKeyTotal.raw_key_total
