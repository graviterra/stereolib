import CyclicOximeCircuitBonds

namespace RingProjectedComponentTotal
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies CyclicOximeOccurrenceStem
open private source children cut incidentAt? component? remoteDistance from TetraStereo.Engine.RingAlkeneAuxiliary
open private tree_root unpack from TetraStereo.Engine.RingRawForkExchange

/-- Each branch carries the history required to locate the represented
atom. The bound counts nodes along a path, including its terminal node. -/
def Bounded : Nat → Tree → Prop
  | 0,_ => False
  | f+1,t => (source t).atom ∈ (source t).history ∧ ∀ c ∈ children t, Bounded f c

private theorem later {t f g} (b : Bounded f t) (le : f ≤ g) : Bounded g t := by
  induction f generalizing g t with
  | zero => contradiction
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g => exact ⟨b.1,fun c hc => ih (b.2 c hc) (by omega)⟩

theorem generated {m f p t} (built : occurrenceTree? m f p = some t) (seen : p.atom ∈ p.history) :
    Bounded (f+1) t := by
  induction f generalizing p t with
  | zero =>
    unfold occurrenceTree? at built
    split at built <;> cases built
    exact ⟨seen,by simp [children,CanonicalSourceForest.toList]⟩
  | succ f ih =>
    obtain ⟨cs,all,eq⟩ := Option.bind_eq_some_iff.mp built
    cases eq
    refine ⟨seen,?_⟩
    intro c hc
    simp only [children,unpack] at hc
    obtain ⟨q,hq,sub⟩ := RingRetainedUnitPass.forOutput all hc
    exact ih sub (by rw [m.canonicalChildren_history p q hq]; simp)

/-- Child projection is a local filter and transformation. Exterior
children retain their complete original subtrees. -/
def projectChild (inside once : Nat → Nat → Bool) (p : CanonicalBranchNode) (t : Tree) : Option Tree :=
  match t with
  | .node n _ =>
    if !inside p.atom n.atom then some t else
    match n.provenance with
    | .multipleBondDuplicate _ =>
      if once p.atom n.atom && (n.atom == p.parent || !p.history.contains n.atom) then none else some t
    | .realAtom => some (project inside once t)
    | _ => some t

theorem childList (inside once : Nat → Nat → Bool) (p : CanonicalBranchNode) (cs : CanonicalSourceForest) :
    (projectForest inside once p cs).toList = cs.toList.filterMap (projectChild inside once p) := by
  induction cs using CanonicalSourceForest.rec (motive_1 := fun _ => True) with
  | node => trivial
  | nil => rfl
  | cons t ts _ ih =>
    cases t with
    | node n kids =>
      cases h : inside p.atom n.atom <;> cases k : n.provenance <;>
        by_cases drop : once p.atom n.atom = true ∧ (n.atom = p.parent ∨ n.atom ∉ p.history) <;>
        simp [projectForest,projectChild,project,CanonicalSourceForest.toList,h,k,ih,drop]

theorem projected {t f} (b : Bounded f t) (inside once : Nat → Nat → Bool) :
    Bounded f (project inside once t) := by
  induction f generalizing t with
  | zero => contradiction
  | succ f ih =>
    cases t with
    | node n cs =>
      refine ⟨b.1,?_⟩
      intro v hv
      change v ∈ (projectForest inside once n cs).toList at hv
      rw [childList] at hv
      obtain ⟨c,hc,h⟩ := List.mem_filterMap.mp hv
      have orig := b.2 c hc
      have pr := ih orig
      cases c with
      | node q ts =>
        cases e : inside n.atom q.atom <;> cases k : q.provenance <;>
          by_cases drop : once n.atom q.atom = true ∧ (q.atom = n.parent ∨ q.atom ∉ n.history) <;>
          simp [projectChild,e,k,drop] at h <;> subst v <;> assumption

/-- Each descent adds at most one level to the back component. -/
theorem incidence {f t back path sides} (tree : Bounded f t) (prev : ∀ b ∈ back, Bounded f b)
    (read : incidentAt? path back t = some sides) : ∀ s ∈ sides, Bounded (f+path.length) s := by
  induction path generalizing f t back with
  | nil =>
    cases read
    intro s hs
    rcases List.mem_append.mp hs with a|b
    · exact prev s (by simpa using a)
    · cases f with
      | zero => contradiction
      | succ f => exact later (tree.2 _ b) (by simp)
  | cons a path ih =>
    unfold incidentAt? at read
    split at read <;> try contradiction
    rename_i c chosen
    have mem := (List.mem_filter.mp (chosen ▸ List.mem_cons_self)).1
    cases f with
    | zero => contradiction
    | succ f =>
      have next := later (tree.2 c mem) (show f ≤ f+2 by omega)
      have cb : Bounded (f+2) (cut t c back) := by
        refine ⟨tree.1,?_⟩
        intro u hu
        simp only [cut,children,unpack] at hu
        rcases List.mem_append.mp hu with left|right
        · exact prev _ (by simpa using left)
        · exact later (tree.2 _ (List.mem_of_mem_erase right)) (by omega)
      have total := ih next (fun b hb => (Option.mem_some_iff.mp hb) ▸ cb) read
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using total

theorem key_total {m : RawMolecule} (iso : m.localizedMancudeEdges = []) {t f} (b : Bounded f t)
    (depth : Nat) (back : Tree) : ∃ key, CyclicOximeOccurrenceStem.key? m f depth back t = some key := by
  induction f generalizing t depth back with
  | zero => contradiction
  | succ f ih =>
    let n := source t
    have z : (m.canonicalRule1aLabelAuthoritative? n).isSome := by
      cases h : n.provenance <;> simp [canonicalRule1aLabelAuthoritative?,mancudeRule1aLabelAuthoritative?,
        h,iso,containsUndirectedEdge]
    have seen := Rule1bRepresentedAtomObservation.firstNatIndex?_eq_some_of_mem n.atom (List.mem_reverse.mpr b.1)
    have dist : (remoteDistance depth n).isSome := by
      obtain ⟨v,hv⟩ := seen
      change firstNatIndex? n.atom n.history.reverse = some v at hv
      cases h : n.provenance <;> simp [remoteDistance,CanonicalBranchNode.forcedLeaf,h,
        Rule1bRepresentedProfileFidelity.representedRule1bObservation,
        Rule1bRepresentedAtomObservation.canonicalRepresentedSphere?,hv]
    obtain ⟨lab,hl⟩ := Option.isSome_iff_exists.mp z
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp dist
    have root : ∃ k, m.canonicalRootKeyAuthoritativeWithRule1b? (remoteDistance depth) n true = some k := by
      simp [canonicalRootKeyAuthoritativeWithRule1b?,hl,hd]
    obtain ⟨r,hr⟩ := root
    obtain ⟨ks,hks⟩ := CertifiedLocalizedCIPInput.mapM_total_of_forall_exists
      (fun c => CyclicOximeOccurrenceStem.key? m f (depth+1) (cut t c (some back)) c)
      (children t) (fun c hc => ih (b.2 _ hc) _ _)
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨ks,hks,Option.bind_eq_some_iff.mpr ⟨r,hr,rfl⟩⟩⟩

theorem projected_keys {m root t path sides} (iso : m.localizedMancudeEdges = [])
    (built : occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root) = some t)
    (inside once : Nat → Nat → Bool) (length : path.length ≤ m.atomCount)
    (found : incidentAt? path none (project inside once t) = some sides) :
    ∀ s ∈ sides, ∃ k, CyclicOximeOccurrenceStem.key? m (2*m.atomCount+3) 1 (project inside once t) s = some k := by
  have b := projected (generated built (by simp [canonicalCenterRoot])) inside once
  intro s hs
  exact key_total iso (later (incidence b (by simp) found s hs) (by omega)) _ _

end RingProjectedComponentTotal
assert_kernel_only RingProjectedComponentTotal.projected_keys
