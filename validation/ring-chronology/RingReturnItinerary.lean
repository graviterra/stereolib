import CyclicOximeReturnTotal

namespace RingReturnItinerary
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingReturnWalk RingCoreCopies
open CyclicOximeOccurrenceStem
open private child from TetraStereo.Engine.RingEndocyclicCoreCut
open private singles from PartnerDonorBranches
open private source children incidentAt? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- A physical methylene itinerary. Only bond records, atom labels and
physical atom indices occur in its hypotheses. -/
inductive Arm (m : RawMolecule) : Nat → List Nat → Nat → Prop
  | stop {prev last} (z : m.atomZAt last = 6) : Arm m prev [] last
  | step {prev a rest last h j}
      (z : m.atomZAt a = 6) (one : m.atomZAt h = 1) (two : m.atomZAt j = 1)
      (noSelf : a ∉ [prev,rest.headD last,h,j])
      (bonds : (PartnerDonorBranches.inventory m a).Perm (singles [prev,rest.headD last,h,j]))
      (leafH : PartnerDonorBranches.inventory m h = [(a,1)])
      (leafJ : PartnerDonorBranches.inventory m j = [(a,1)])
      (tail : Arm m a rest last) : Arm m prev (a::rest) last

/-- Following physical atom IDs with the production single-bond occurrence constructor. -/
def through (p : CanonicalBranchNode) (xs : List Nat) := xs.foldl nextNode p

theorem history (p : CanonicalBranchNode) (xs : List Nat) :
    (through p xs).history = xs.reverse ++ p.history := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih => simpa [through,List.reverse_cons,List.append_assoc] using ih (nextNode p a)

def finish (p : CanonicalBranchNode) (xs : List Nat) (last : Nat) := nextNode (through p xs) last

theorem fresh {p xs a} (away : a ∉ xs ∧ a ∉ p.history) :
    (finish p xs a).provenance = .realAtom := by
  simp [finish,nextNode,child,history,away.1,away.2]

theorem closes {p : CanonicalBranchNode} {old : List Nat} {d : Nat} (root : p.history.reverse = d::old)
    (xs : List Nat) : (finish p xs d).provenance = .ringDuplicate 0 := by
  have rev : (through p xs).history.reverse = d :: (old ++ xs) := by simp [history,root]
  have mem : d ∈ (through p xs).history := List.mem_reverse.mp (rev ▸ List.mem_cons_self)
  simp [finish,nextNode,child,mem,canonicalHistoryDistance,rev,firstNatIndex?]

/-- The interior vertices are required to be fresh along this single path.
The endpoint may already have appeared, allowing the same result on the
unvisited arm and on the return to the original root. -/
theorem walk {m p xs last} (arm : Arm m p.atom xs last) (simple : xs.Nodup)
    (disjoint : ∀ a ∈ xs, a ∉ p.history) :
    Walk m (nextNode p (xs.headD last)) (xs.tail ++ (if xs.isEmpty then [] else [last]))
      (finish p xs last) := by
  induction xs generalizing p with
  | nil =>
    cases arm with
    | stop z =>
      apply Walk.stop _ z
      by_cases h : last ∈ p.history <;> simp [nextNode,child,h]
  | cons a rest ih =>
    cases arm with
    | @step _ _ _ _ h j z one two noSelf bonds leafH leafJ tail =>
      let q := nextNode p a
      have sub := List.nodup_cons.mp simple
      have free : ∀ b ∈ rest, b ∉ q.history := by
        intro b hb
        change b ∉ a :: p.history
        simp only [List.mem_cons,not_or]
        exact ⟨fun e => sub.1 (e ▸ hb),disjoint b (by simp [hb])⟩
      have next := ih (p := q) tail sub.2 free
      have total := Walk.step (p := q) (next := rest.headD last)
        (show q.provenance = .realAtom by simp [q,child,disjoint a (by simp)])
        z noSelf bonds one two leafH leafJ next
      cases rest <;> exact total

open private tree_root from TetraStereo.Engine.RingRawForkExchange
open private child_tree from TetraStereo.Engine.RingInteriorCarbonRanks
open private all_sources from TetraStereo.Engine.RingValenceLeaves

theorem terminal_tree {m k t tip} (sp : Path m k t tip) {n p}
    (built : occurrenceTree? m n p = some t) : ∃ g, occurrenceTree? m g (source tip) = some tip := by
  induction sp generalizing n p with
  | stop z => exact ⟨n,tree_root built ▸ built⟩
  | step _ perm _ _ _ ih =>
    obtain ⟨g,_,b⟩ := child_tree built (perm.mem_iff.mpr List.mem_cons_self)
    exact ih b

/-- The occurrence on the far side of a simple ring closes at the original
root and has no represented children. The entering history is the first arm. -/
theorem closure {m p xs d old} (arm : Arm m p.atom xs d) (simple : xs.Nodup)
    (away : ∀ a ∈ xs, a ∉ p.history) (root : p.history.reverse = d::old) {t fuel}
    (built : occurrenceTree? m fuel (nextNode p (xs.headD d)) = some t) :
    ∃ tip, Path m xs.length t tip ∧ (source tip).atom = d ∧
      (source tip).provenance = .ringDuplicate 0 ∧ children tip = [] := by
  have w := walk arm simple away
  obtain ⟨tip,sp,src⟩ := RingReturnWalk.lift w built
  have len : (xs.tail ++ (if xs.isEmpty then [] else [d])).length = xs.length := by
    cases xs <;> simp
  rw [len] at sp
  have dup := closes root xs
  have leaf : (finish p xs d).forcedLeaf = true := by simp [CanonicalBranchNode.forcedLeaf,dup]
  obtain ⟨_,b⟩ := terminal_tree sp built
  have kids := all_sources b
  rw [src] at kids
  simp [canonicalChildren,leaf] at kids
  exact ⟨tip,sp,congrArg CanonicalBranchNode.atom src,src ▸ dup,kids⟩

end RingReturnItinerary
assert_kernel_only RingReturnItinerary.closure
