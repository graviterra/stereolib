import TetraStereo.Engine.RingCorePrefix
import TetraStereo.Engine.RingAlkenePriorityTransfer

/-! Transfer complete production ligand keys across edits behind a visited
attachment. Retained atoms use aligned indices and incident bond order. -/
namespace TetraStereo.Engine.RingFragmentTransfer
open OneCenter RawMolecule RingCorePrefix
open private child expand from TetraStereo.Engine.RingEndocyclicCoreCut
open private raw_tip from TetraStereo.Engine.RingCorePrefix

/-- Compare written chemistry only on the retained region and on the atoms
at the cut. There is no neighborhood condition at a boundary vertex. -/
def Matches (m t : RawMolecule) (region boundary : List Nat) : Prop :=
  (∀ a ∈ region ++ boundary, m.atomZAt a = t.atomZAt a ∧ m.atomMassAt a = t.atomMassAt a) ∧
  ∀ v ∈ region, m.canonicalIncidentNeighbors v = t.canonicalIncidentNeighbors v ∧
    ∀ a ∈ m.canonicalIncidentNeighbors v,
      (a ∈ region ∨ a ∈ boundary) ∧ m.bondOrder v a = t.bondOrder v a ∧
      m.isTrigonalPyramidalOxidoRootEdge a v = t.isTrigonalPyramidalOxidoRootEdge a v ∧
      (1 < m.bondOrder v a → m.mancudeRule1aLabelAuthoritative? v a = t.mancudeRule1aLabelAuthoritative? v a)

instance (m t : RawMolecule) (region boundary : List Nat) : Decidable (Matches m t region boundary) := by
  unfold Matches
  infer_instance

private structure Inside (m t : RawMolecule) (region boundary : List Nat) (n : CanonicalBranchNode) : Prop where
  head : n.history.head? = some n.atom
  protectedAtoms : boundary ⊆ n.history
  member : n.atom ∈ region ++ boundary
  interior : n.forcedLeaf = false → n.atom ∈ region
  label : m.canonicalRule1aLabelAuthoritative? n = t.canonicalRule1aLabelAuthoritative? n

private theorem seeds {m t region boundary n} (agree : Matches m t region boundary)
    (inside : Inside m t region boundary n) (live : n.forcedLeaf = false) :
    m.canonicalChildCopies n = t.canonicalChildCopies n := by
  obtain ⟨neighbors,edges⟩ := agree.2 n.atom (inside.interior live)
  rw [canonicalChildCopies_eq_erase_seed,canonicalChildCopies_eq_erase_seed]
  congr 1
  unfold canonicalSeedCopies
  rw [← neighbors]
  apply List.flatMap_congr
  intro w hw
  obtain ⟨_,order,ox,_⟩ := edges w hw
  have eq : m.canonicalBondOrder n w = t.canonicalBondOrder n w := by
    unfold canonicalBondOrder
    split
    next a b history =>
      have same : a = n.atom := by simpa [history] using inside.head
      by_cases back : w = b
      · subst w; rw [same,ox,order]
      · simp [back,order]
    next => exact order
  rw [eq]

private theorem descend {m t region boundary n} (agree : Matches m t region boundary)
    (inside : Inside m t region boundary n) (live : n.forcedLeaf = false) (w i : Nat)
    (mem : (w,i) ∈ m.canonicalChildCopies n) : Inside m t region boundary (child n (w,i)) := by
  rw [canonicalChildCopies_eq_erase_seed] at mem
  have seed := mem_of_mem_eraseCanonicalParentCopy _ _ _ mem
  obtain ⟨a,ha,block⟩ := List.mem_flatMap.mp seed
  obtain ⟨j,hj,pair⟩ := List.mem_map.mp block
  cases pair
  obtain ⟨near,_,_,piLabel⟩ := (agree.2 n.atom (inside.interior live)).2 w ha
  have member : w ∈ region ++ boundary := List.mem_append.mpr near
  refine ⟨rfl,fun v hv => List.mem_cons_of_mem _ (inside.protectedAtoms hv),member,?_,?_⟩
  · intro real
    rcases near with localMem | cut
    · exact localMem
    · have visited := inside.protectedAtoms cut
      by_cases zero : i = 0 <;> simp [child,CanonicalBranchNode.forcedLeaf,zero,visited] at real
  · by_cases zero : i = 0
    · by_cases seen : w ∈ n.history <;>
        simp [child,canonicalRule1aLabelAuthoritative?,zero,seen,(agree.1 w member).1]
    · have bound : i < m.canonicalBondOrder n w := List.mem_range.mp hj
      have multiple : 1 < m.bondOrder n.atom w := by
        unfold canonicalBondOrder at bound
        split at bound
        · split at bound <;> first | exact lt_of_le_of_lt (Nat.pos_of_ne_zero zero) bound | omega
        · exact lt_of_le_of_lt (Nat.pos_of_ne_zero zero) bound
      simp [child,canonicalRule1aLabelAuthoritative?,zero,piLabel multiple]

private theorem fixed_depth {m t region boundary} (agree : Matches m t region boundary)
    (obs : CanonicalBranchNode → Option Nat) (fuel : Nat) {n} (inside : Inside m t region boundary n) :
    m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel n =
    t.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel n := by
  have parts {n} (inside : Inside m t region boundary n) :
      m.canonicalChildren n = t.canonicalChildren n ∧ m.canonicalTerminal n = t.canonicalTerminal n ∧
      ∀ b, m.canonicalRootKeyAuthoritativeWithRule1b? obs n b = t.canonicalRootKeyAuthoritativeWithRule1b? obs n b := by
    have kids : m.canonicalChildren n = t.canonicalChildren n := by
      cases h : n.forcedLeaf with
      | true => simp [canonicalChildren,h]
      | false => rw [expand m n h,expand t n h,seeds agree inside h]
    have terminal : m.canonicalTerminal n = t.canonicalTerminal n := by simp [canonicalTerminal,kids]
    have root (b : Bool) : m.canonicalRootKeyAuthoritativeWithRule1b? obs n b =
        t.canonicalRootKeyAuthoritativeWithRule1b? obs n b := by
      simp [canonicalRootKeyAuthoritativeWithRule1b?,inside.label,(agree.1 n.atom inside.member).2]
    exact ⟨kids,terminal,root⟩
  induction fuel generalizing n with
  | zero =>
    obtain ⟨_,terminal,root⟩ := parts inside
    simp [buildCanonicalBranchKeyAuthoritativeWithRule1b,terminal,root]
  | succ f ih =>
    obtain ⟨kids,terminal,root⟩ := parts inside
    have same : (m.canonicalChildren n).mapM (m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs f) =
        (m.canonicalChildren n).mapM (t.buildCanonicalBranchKeyAuthoritativeWithRule1b obs f) := by
      apply LocalizedMarkedTerminalGaugeSwap.mapM_congr
      intro c hc
      cases h : n.forcedLeaf with
      | true => simp [canonicalChildren,h] at hc
      | false =>
        rw [expand m n h] at hc
        obtain ⟨⟨w,i⟩,seed,rfl⟩ := List.mem_map.mp hc
        exact ih (descend agree inside h w i seed)
    rw [kids] at same
    simp only [buildCanonicalBranchKeyAuthoritativeWithRule1b,terminal,root,kids,same]

private theorem root_flag {m : RawMolecule} {obs n b k}
    (read : m.canonicalRootKeyAuthoritativeWithRule1b? obs n b = some k) : k.complete = b := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rfl

private theorem map_done {α β : Type} (f g : α → Option β) (xs : List α) (ys : List β)
    (read : xs.mapM f = some ys) (agree : ∀ x y, y ∈ ys → f x = some y → g x = some y) :
    xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => exact read
  | cons x xs ih =>
    rw [List.mapM_cons] at read ⊢
    obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨vs,hvs,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [agree x v (by simp) hv,ih vs hvs (fun a b hb => agree a b (by simp [hb]))]

/-- A complete production key is identical with any additional fuel, including
all occurrence metadata and lower-rule fields. -/
theorem complete_stable {m : RawMolecule} {obs : CanonicalBranchNode → Option Nat}
    (fuel extra : Nat) {n k} (read : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel n = some k)
    (done_ : k.complete = true) : m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs (fuel+extra) n = some k := by
  induction fuel generalizing n k with
  | zero =>
    have terminal := (root_flag read).symm.trans done_
    cases extra <;> simpa [buildCanonicalBranchKeyAuthoritativeWithRule1b,terminal] using read
  | succ f ih =>
    rw [Nat.succ_add,buildCanonicalBranchKeyAuthoritativeWithRule1b] at ⊢
    rw [buildCanonicalBranchKeyAuthoritativeWithRule1b] at read
    by_cases leaf : m.canonicalTerminal n
    · simpa [leaf] using read
    simp only [leaf,Bool.false_eq_true,↓reduceIte] at read ⊢
    split at read
    · contradiction
    next room =>
      rw [if_neg room]
      obtain ⟨xs,kids,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨sorted,sort,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨root,r,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      have allDone := (root_flag r).symm.trans done_
      have longer := map_done _ (m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs (f+extra)) _ _ kids
        (fun _ x hx built => ih built (List.all_eq_true.mp allDone x ((sortCanonicalKeys?_perm _ _ sort).mem_iff.mpr hx)))
      simp [longer,sort,r]

private theorem done_arm {m : RawMolecule} {xs v k}
    (ok : RingEndocyclicClosure.armKey? m xs v = some k) : k.complete = true := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨key,_,out⟩ := Option.bind_eq_some_iff.mp rest
  cases complete : key.complete <;> simp [complete] at out
  simpa [← out] using complete

/-- Both molecular calls use their own atom counts. Equality covers Rule 1a,
represented-atom Rule 1b, isotope mass, and the stored occurrence tree. -/
theorem arm_key_eq {m t : RawMolecule} {region boundary : List Nat}
    (agree : Matches m t region boundary) (leading : List Nat) (p v : Nat)
    (localMem : v ∈ region) (cut : boundary ⊆ p :: leading.reverse) {x y}
    (left : RingEndocyclicClosure.armKey? m (leading ++ [p]) v = some x)
    (right : RingEndocyclicClosure.armKey? t (leading ++ [p]) v = some y) : x = y := by
  let n := tip v p leading.reverse
  have mem : v ∈ region ++ boundary := List.mem_append_left _ localMem
  have inside : Inside m t region boundary n := ⟨rfl,fun _ h => List.mem_cons_of_mem _ (cut h),
    mem,fun _ => localMem,by simp [n,tip,canonicalRule1aLabelAuthoritative?,(agree.1 v mem).1]⟩
  have l := complete_stable (m.atomCount+1) (t.atomCount+1) (raw_tip leading left).1 (done_arm left)
  have r := complete_stable (t.atomCount+1) (m.atomCount+1) (raw_tip leading right).1 (done_arm right)
  rw [Nat.add_comm (t.atomCount+1) (m.atomCount+1)] at r
  exact Option.some.inj (l.symm.trans ((fixed_depth agree _ _ inside).trans r))

/-- Retained component after deleting the already visited core atoms. Agreement
is checked on every outgoing edge afterwards, including exits into the core. -/
def retained (m : RawMolecule) (cut : List Nat) (v : Nat) : List Nat :=
  let edges := m.bonds.filterMap fun b =>
    if cut.contains b.source || cut.contains b.target then none else some (b.source,b.target)
  edgeComponent edges (m.atomCount+1) [v] [v]

open Rule1bRepresentedProfileFidelity (representedRule1bObservation)

private theorem publish {m : RawMolecule} {route : List Nat} {v fuel n k}
    (located : RingChemicalPriority.occurrence? m (route ++ [v]) = some n)
    (room : fuel ≤ m.atomCount+1)
    (read : m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation fuel n = some k)
    (done_ : k.complete = true) : RingEndocyclicClosure.armKey? m route v = some k := by
  obtain ⟨extra,depth⟩ := Nat.exists_eq_add_of_le room
  have full := complete_stable _ extra read done_
  rw [← depth] at full
  simp [RingEndocyclicClosure.armKey?,located,full,done_]

/-- Locate the exterior arm in both graphs and expand it only in the first.
The two complete production readbacks are consequences of the check. -/
def sharedArm? (m t : RawMolecule) (leading : List Nat) (p v : Nat) :
    Option {k : CanonicalBranchKey // RingEndocyclicClosure.armKey? m (leading ++ [p]) v = some k ∧
      RingEndocyclicClosure.armKey? t (leading ++ [p]) v = some k} := do
  let cut := p :: leading.reverse
  let region := retained m cut v
  let n := tip v p leading.reverse
  let route := (leading ++ [p]) ++ [v]
  if hm : RingChemicalPriority.occurrence? m route = some n then
    if ht : RingChemicalPriority.occurrence? t route = some n then
      if ha : Matches m t region cut ∧ v ∈ region then
        let fuel := min (m.atomCount+1) (t.atomCount+1)
        let ⟨k,read⟩ ← (m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation fuel n).attach
        if done_ : k.complete then
          have mem : v ∈ region ++ cut := List.mem_append_left _ ha.2
          have inside : Inside m t region cut n := ⟨rfl,fun _ h => List.mem_cons_of_mem _ h,
            mem,fun _ => ha.2,by simp [n,tip,canonicalRule1aLabelAuthoritative?,(ha.1.1 v mem).1]⟩
          have same := fixed_depth ha.1 representedRule1bObservation fuel inside
          return ⟨k,publish hm (Nat.min_le_left ..) read done_,
            publish ht (Nat.min_le_right ..) (same.symm.trans read) done_⟩
        else none
      else none
    else none
  else none

/-- Transfer an observed weak Rule 1a bound on the reference ligand to
a strict senior ligand on the target. The shared-arm certificate supplies
both molecular ring keys. The pendant comparison is between graphs. -/
theorem senior_from_reference {m t : RawMolecule} {route : List Nat} {ring old newLig : Nat}
    (shared : {k : CanonicalBranchKey // RingEndocyclicClosure.armKey? m route ring = some k ∧
      RingEndocyclicClosure.armKey? t route ring = some k})
    (reference : {k : CanonicalBranchKey // RingEndocyclicClosure.armKey? m route old = some k})
    (test : {k : CanonicalBranchKey // RingEndocyclicClosure.armKey? t route newLig = some k})
    (bound : (RingEndocyclicClosure.rule1a shared.val reference.val).isGE)
    (pendants : RingEndocyclicClosure.rule1a reference.val test.val = .gt) :
    RingEndocyclicClosure.Senior t route ring newLig := by
  refine ⟨_,_,shared.property.2,test.property,?_⟩
  unfold RingEndocyclicClosure.rule1a at *
  rw [← RingRationalLigand.compare_projection] at bound pendants ⊢
  exact (RingAlkenePriorityTransfer.lower_bound_exact _ _).mpr pendants _ bound

end TetraStereo.Engine.RingFragmentTransfer
assert_kernel_only TetraStereo.Engine.RingFragmentTransfer.arm_key_eq
assert_kernel_only TetraStereo.Engine.RingFragmentTransfer.complete_stable
assert_kernel_only TetraStereo.Engine.RingFragmentTransfer.senior_from_reference
