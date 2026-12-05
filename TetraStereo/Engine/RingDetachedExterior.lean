import TetraStereo.Engine.RingAlkeneLocality
import TetraStereo.OneCenter.RawLocalizedChildCopyTransport
import TetraStereo.OneCenter.ExplicitHydrogenDoubleBondEndpointCount

/-! Path-local whole-core detachment for cyclic exterior ligands. -/
namespace TetraStereo.Engine.RingDetachedExterior
open OneCenter RawMolecule RingAlkeneLocality
open private assemble leaf from TetraStereo.Engine.RingAlkeneLocality
open private reached_two from TetraStereo.Engine.RingEndocyclicClosure
open private child from TetraStereo.Engine.RingEndocyclicCoreCut

private theorem yields {s : Site} (exactRows : s.mol.WrittenNeighborExact) (fuel : Nat)
    (seen : List Nat) (prev v : Nat) (nodup : seen.Nodup)
    (bound : ∀ a ∈ seen, a < s.mol.atomCount) (valid : v < s.mol.atomCount)
    (pos : 0 < fuel) (budget : s.mol.atomCount+2 ≤ seen.length+fuel) :
    ∃ k, detachedFrom? s fuel seen prev v = some k := by
  induction fuel generalizing seen prev v with
  | zero => omega
  | succ fuel ih =>
    by_cases stop : (v == s.near || v == s.far || seen.contains v) = true
    · exact ⟨_,by simp only [detachedFrom?,stop,↓reduceIte]; rfl⟩
    have unused : v ∉ seen := by intro h; simp [h] at stop
    have next : (v :: seen).Nodup := List.nodup_cons.mpr ⟨unused,nodup⟩
    have within : ∀ a ∈ v :: seen, a < s.mol.atomCount := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact valid
      · exact bound a ha
    have length := LocalizedGenericMarkedRecalculation.GoodNode.length_le
      (mol := s.mol) (node := ⟨v,prev,v::seen,.realAtom⟩) ⟨next,within⟩
    change (v::seen).length ≤ s.mol.atomCount at length
    simp only [List.length_cons] at length
    unfold detachedFrom?
    simp only [stop]
    suffices kids : ∃ xs, (s.mol.writtenNeighbors v).mapM (fun w => do
        let extra := List.replicate (s.mol.bondOrder v w - 1) (leaf (s.mol.atomZAt w))
        if w == prev then return extra
        return (← detachedFrom? s fuel (v::seen) v w) :: extra) = some xs by
      obtain ⟨xs,built⟩ := kids
      exact ⟨_,Option.bind_eq_some_iff.mpr ⟨xs,built,rfl⟩⟩
    apply CertifiedLocalizedCIPInput.mapM_total_of_forall_exists
    intro w hw
    by_cases parent : w = prev
    · simp [parent]
    have bounded := (WrittenNeighborExact.at s.mol exactRows ⟨v,valid⟩).2.1 w hw
    obtain ⟨k,hk⟩ := ih (v::seen) v w next within bounded (by omega) (by simp; omega)
    simp [parent,hk]

/-- The production-sized budget always completes the independent detached
fragment on two in-range attachments, even when neither core atom lies on an
exterior cycle. No successful traversal or acyclicity witness is required. -/
theorem detached_total (s : Site) (exactRows : s.mol.WrittenNeighborExact)
    (near : s.near < s.mol.atomCount) (ring : s.ring < s.mol.atomCount)
    (pendant : s.pendant < s.mol.atomCount) : ∃ pair, detached? s = some pair := by
  have arm (a : Nat) (bound : a < s.mol.atomCount) :=
    yields exactRows (s.mol.atomCount+1) [s.near] s.near a (by simp)
      (by simpa using near) bound (by omega) (by simp; omega)
  obtain ⟨x,hx⟩ := arm _ ring
  obtain ⟨y,hy⟩ := arm _ pendant
  exact ⟨(x,y),by simp [detached?,detachedArm?,hx,hy]⟩

/-- All detached layers, including their sibling slots, depend on the set
of blocked atoms and the incoming atom. The same atom may enter several
paths. Its order or multiplicity in the blocked list is immaterial. -/
theorem blocked_set_suffices (s t : Site) (graph : s.mol = t.mol) (fuel : Nat)
    (xs ys : List Nat) (prev v : Nat)
    (same : ∀ a, (a = s.near ∨ a = s.far ∨ a ∈ xs) ↔ (a = t.near ∨ a = t.far ∨ a ∈ ys)) :
    detachedFrom? s fuel xs prev v = detachedFrom? t fuel ys prev v := by
  induction fuel generalizing xs ys prev v with
  | zero => rfl
  | succ f ih =>
    have stop : (v == s.near || v == s.far || xs.contains v) =
        (v == t.near || v == t.far || ys.contains v) := by
      apply Bool.eq_iff_iff.mpr
      simpa [or_assoc] using same v
    have step (w : Nat) := ih (v::xs) (v::ys) v w (by
      intro a
      simp only [List.mem_cons]
      have := same a
      tauto)
    simp only [detachedFrom?,graph,stop,step]

/-- One coordinate selects a physical neighbour and a copy index. Zero is
the ordinary bond, with the reverse ordinary bond suppressed. Positive
indices distinguish both duplicates of a triple bond. -/
abbrev Step := Nat × Nat

inductive Kind where
  | real | closure | multiple
  deriving DecidableEq, Repr

private def kind (n : CanonicalBranchNode) : Option Kind :=
  match n.provenance with
  | .realAtom => some .real
  | .ringDuplicate _ => some .closure
  | .multipleBondDuplicate _ => some .multiple
  | .phantom _ => none

/-- Query the actual generated child indexed by the physical edge and copy
index. Every such seed generates exactly the corresponding canonical child. -/
def productionAt? (m : RawMolecule) : List Step → CanonicalBranchNode → Option (Nat × Kind)
  | [],n => (kind n).map (n.atom, ·)
  | step::rest,n => do
    guard (!n.forcedLeaf && (m.canonicalChildCopies n).contains step)
    productionAt? m rest (child n step)

/-- The seeds admitted by the trace reader index exactly the actual
canonical child list, with every positive copy retained separately. -/
theorem production_children (m : RawMolecule) (n : CanonicalBranchNode) :
    (if n.forcedLeaf then [] else (m.canonicalChildCopies n).map (child n)) = m.canonicalChildren n := by
  rfl

/-- Independent trace reader. Two core atoms start blocked. Each real step
adds one atom only to the path taken. The previous atom identifies the
single ordinary continuation which belongs to the incoming edge. -/
def exteriorAt? (s : Site) : List Step → List Nat → Nat → Nat → Bool → Option (Nat × Kind)
  | path,seen,prev,v,piCopy =>
    let k := if piCopy then Kind.multiple else
      if v == s.near || v == s.far || seen.contains v then .closure else .real
    match path with
    | [] => some (v,k)
    | (w,i)::rest => do
      guard (k == .real && (s.mol.writtenNeighbors v).contains w &&
        i < s.mol.bondOrder v w && !(w == prev && i == 0))
      exteriorAt? s rest (v::seen) v w (i != 0)

private theorem seed_iff {m : RawMolecule} (admit : m.StereochemicalAdmissible)
    (n : CanonicalBranchNode) (bound : n.atom < m.atomCount)
    (orders : ∀ w, m.canonicalBondOrder n w = m.bondOrder n.atom w) (w i : Nat) :
    (w,i) ∈ m.canonicalChildCopies n ↔
      w ∈ m.writtenNeighbors n.atom ∧ i < m.bondOrder n.atom w ∧ ¬ (w=n.parent ∧ i=0) := by
  have phys := WrittenNeighborExact.at m admit.2 ⟨n.atom,bound⟩
  have neighbours : w ∈ m.canonicalIncidentNeighbors n.atom ↔ w ∈ m.writtenNeighbors n.atom := by
    rw [m.mem_canonicalIncidentNeighbors_iff _ admit.1.1]
    constructor
    · intro h
      have range := m.neighbor_lt_atomCount_of_bondOrder_pos admit.1.1 n.atom w
        (by rintro rfl; simp [bondOrder] at h) h
      exact (phys.2.2 ⟨w,range⟩).mpr h
    · intro h
      exact (phys.2.2 ⟨w,phys.2.1 _ h⟩).mp h
  rw [m.canonicalChildCopies_eq_filter_seed n admit.1.2]
  simp [canonicalSeedCopies,orders,neighbours,and_assoc]
  tauto

/-- All valid and invalid traces agree, including duplicate kind. Histories
may come from any longer core traversal whose blocked atoms coincide with
the two endpoints and the exterior ancestors. Two prior atoms suffice to
put all later expansion beyond the special first-edge oxido convention. -/
private theorem trace_eq (s : Site) (admit : s.mol.StereochemicalAdmissible) (path : List Step)
    (seen : List Nat) (prev v : Nat) (piCopy : Bool) (n : CanonicalBranchNode)
    (atom : n.atom = v) (parent : n.parent = prev) (bound : v < s.mol.atomCount)
    (deep : 2 ≤ n.history.tail.length)
    (blocked : ∀ w, w ∈ n.history.tail ↔ w = s.near ∨ w = s.far ∨ w ∈ seen)
    (head : n.history = v :: n.history.tail)
    (tag : kind n = some (if piCopy then .multiple else
      if v == s.near || v == s.far || seen.contains v then .closure else .real)) :
    productionAt? s.mol path n = exteriorAt? s path seen prev v piCopy := by
  induction path generalizing seen prev v piCopy n with
  | nil => simp [productionAt?,exteriorAt?,tag,atom]
  | cons step rest ih =>
    obtain ⟨w,i⟩ := step
    let k := if piCopy then Kind.multiple else if v == s.near || v == s.far || seen.contains v then .closure else .real
    change kind n = some k at tag
    have live : (!n.forcedLeaf) = (k == .real) := by
      cases hk : k <;> rw [hk] at tag <;> cases h : n.provenance <;>
        simp [kind,h] at tag <;> simp [CanonicalBranchNode.forcedLeaf,h]
    have orders (a : Nat) : s.mol.canonicalBondOrder n a = s.mol.bondOrder n.atom a := by
      unfold canonicalBondOrder
      split <;> try rfl
      rename_i eq
      simp [eq] at deep
    have seed := seed_iff admit n (atom ▸ bound) orders w i
    rw [atom,parent] at seed
    change (do guard (!n.forcedLeaf && (s.mol.canonicalChildCopies n).contains (w,i))
               productionAt? s.mol rest (child n (w,i))) =
      (do guard (k == .real && (s.mol.writtenNeighbors v).contains w && i < s.mol.bondOrder v w && !(w == prev && i == 0))
          exteriorAt? s rest (v::seen) v w (i != 0))
    rw [live]
    by_cases ok : k = .real ∧ w ∈ s.mol.writtenNeighbors v ∧ i < s.mol.bondOrder v w ∧ ¬(w=prev ∧ i=0)
    · obtain ⟨real,mem,order,back⟩ := ok
      have included := seed.mpr ⟨mem,order,back⟩
      simp only [real,beq_self_eq_true,Bool.true_and,List.contains_iff_mem.mpr included,
        List.contains_iff_mem.mpr mem,decide_eq_true order,Bool.true_and]
      have reverseGuard : (w == prev && i == 0) = false := by simpa using back
      simp [reverseGuard,guard]
      apply ih _ _ _ _ _ rfl (by exact atom)
        ((WrittenNeighborExact.at s.mol admit.2 ⟨v,bound⟩).2.1 _ mem)
      · change 2 ≤ n.history.length
        simp only [List.length_tail] at deep
        omega
      · intro a
        change a ∈ n.history ↔ _
        conv_lhs => rw [head,List.mem_cons,blocked]
        simp only [List.mem_cons]
        tauto
      · rfl
      · change kind (child n (w,i)) = some (if i != 0 then .multiple else
            if w == s.near || w == s.far || (v::seen).contains w then .closure else .real)
        have prior : w ∈ n.history ↔ w = s.near ∨ w = s.far ∨ w ∈ v::seen := by
          conv_lhs => rw [head,List.mem_cons,blocked]
          simp only [List.mem_cons]
          tauto
        have stop : (w == s.near || w == s.far || (v::seen).contains w) = true ↔ w ∈ n.history := by
          simpa [or_assoc] using prior.symm
        by_cases zero : i = 0
        · by_cases old : w ∈ n.history
          · rw [stop.mpr old]
            simp [child,kind,zero,old]
          · have missed : (w == s.near || w == s.far || (v::seen).contains w) = false :=
              Bool.eq_false_iff.mpr (fun hit => old (stop.mp hit))
            rw [missed]
            simp [child,kind,zero,old]
        · simp [child,kind,zero]
    · have bad₁ : ¬ (k = .real ∧ (w,i) ∈ s.mol.canonicalChildCopies n) := by simpa [seed] using ok
      have bad₂ : ¬ (((k = .real ∧ w ∈ s.mol.writtenNeighbors v) ∧ i < s.mol.bondOrder v w) ∧
          (w ≠ prev ∨ i ≠ 0)) := by tauto
      simp [guard,bad₁,bad₂]

/-- An entire prior core traversal may be supplied as an unordered set of
blocked atoms. Its last physical atom is still the incoming neighbour. This
identifies all exterior traces for cores of any length from two atoms up. -/
theorem core_history_trace (s : Site) (admit : s.mol.StereochemicalAdmissible)
    (core seed : List Nat) (prev v : Nat) (lastAtom : core.head? = some prev)
    (deep : 2 ≤ core.length) (inside : s.near ∈ core ∧ s.far ∈ core)
    (same : ∀ a, a ∈ core ↔ a ∈ seed) (bound : v < s.mol.atomCount)
    (fresh : v ∉ core) (path : List Step) :
    productionAt? s.mol path ⟨v,core.head?.getD v,v::core,.realAtom⟩ =
      exteriorAt? s path seed prev v false := by
  rw [lastAtom]
  apply trace_eq s admit path seed prev v false ⟨v,prev,v::core,.realAtom⟩ rfl rfl bound deep
  · intro a
    change a ∈ core ↔ a = s.near ∨ a = s.far ∨ a ∈ seed
    exact ⟨fun h => Or.inr (Or.inr ((same _).mp h)),fun h => by
      rcases h with rfl | rfl | mem
      · exact inside.1
      · exact inside.2
      · exact (same _).mpr mem⟩
  · rfl
  · have hn : v ≠ s.near := fun eq => fresh (eq ▸ inside.1)
    have hf : v ≠ s.far := fun eq => fresh (eq ▸ inside.2)
    have hs : v ∉ seed := fun h => fresh ((same v).mpr h)
    simp [kind,hn,hf,hs]

theorem partner_entered_trace (s : Site) (admit : s.mol.StereochemicalAdmissible)
    (v : Nat) (bound : v < s.mol.atomCount) (near : v ≠ s.near) (far : v ≠ s.far) (path : List Step) :
    productionAt? s.mol path ⟨v,s.near,[v,s.near,s.far],.realAtom⟩ =
      exteriorAt? s path [s.near] s.near v false := by
  apply trace_eq _ admit _ _ _ _ _ _ rfl rfl bound (by exact Nat.le_refl 2)
  · intro w; simp; tauto
  · rfl
  · simp [kind,near,far]

/-- Apply the trace equivalence at the node returned by the actual molecular
arm lookup used to build the partner-entered constitutional key. -/
theorem reached_partner_trace (s : Site) (admit : s.mol.StereochemicalAdmissible)
    (v : Nat) (bound : v < s.mol.atomCount) (near : v ≠ s.near) (far : v ≠ s.far)
    {n : CanonicalBranchNode} (reached : RingChemicalPriority.occurrence? s.mol [s.far,s.near,v] = some n)
    (path : List Step) : productionAt? s.mol path n = exteriorAt? s path [s.near] s.near v false := by
  rw [reached_two reached]
  exact partner_entered_trace s admit v bound near far path

end TetraStereo.Engine.RingDetachedExterior
assert_kernel_only TetraStereo.Engine.RingDetachedExterior.blocked_set_suffices
assert_kernel_only TetraStereo.Engine.RingDetachedExterior.production_children
assert_kernel_only TetraStereo.Engine.RingDetachedExterior.detached_total
assert_kernel_only TetraStereo.Engine.RingDetachedExterior.partner_entered_trace
assert_kernel_only TetraStereo.Engine.RingDetachedExterior.core_history_trace
assert_kernel_only TetraStereo.Engine.RingDetachedExterior.reached_partner_trace
