import TetraStereo.Engine.RingMixedLigandOrder
import TetraStereo.Engine.RingOutwardOriginDepth

/-! At a primary root, changing the duplicate distance origin cannot alter
any comparison, refusal, rank or tetrahedral readback of this reader. -/
namespace TetraStereo.Engine.RingMixedPrimary
open OneCenter RawMolecule RingMixedLigandOrder RingAuxiliaryClosureChoice RingOutwardOriginDepth
open private query side? rank? cmp3 from TetraStereo.Engine.RingMixedLigandOrder
open private source children coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private next_generated from TetraStereo.Engine.RingOutwardOriginDepth
open private tree_root from TetraStereo.Engine.RingRawForkExchange

private theorem root_distance {v n r} (prefixAt : [r] <+: n.history.reverse) (s : Nat) :
    distance? .auxiliary v [r] s n = distance? .construction v [r] s n := by
  have h := observation (v := v) (List.cons_ne_nil r []) prefixAt s
  have zero : gap 0 = id := by funext d; simp [gap]
  have irrelevant : distance? .construction v [] s n = distance? .construction v [r] s n := by
    cases tag : n.provenance <;> simp [distance?,tag]
  simpa [folded?,zero,irrelevant] using h

private theorem build_root {m gen p t r} (tree : RingCoreCopies.occurrenceTree? m gen p = some t)
    (pre : [r] <+: p.history.reverse) (cmp : Cmp CanonicalRule3Key) (view edge fuel depth back obs) :
    build cmp m (distance? .auxiliary view [r]) edge fuel depth back t obs =
    build cmp m (distance? .construction view [r]) edge fuel depth back t obs := by
  induction fuel generalizing gen p t depth back obs with
  | zero => rfl
  | succ k ih =>
    unfold build
    have same : m.canonicalRootKeyAuthoritativeWithRule1b? (distance? .auxiliary view [r] depth)
        (source t) true = m.canonicalRootKeyAuthoritativeWithRule1b? (distance? .construction view [r] depth)
        (source t) true := by
      simp only [tree_root tree,canonicalRootKeyAuthoritativeWithRule1b?,root_distance pre depth]
    rw [same]
    congr 1
    apply RingFrameTransport.mapM_congr_mem
    intro u hu
    obtain ⟨_,q,_,hist,sub⟩ := next_generated tree hu
    have more : [r] <+: q.history.reverse := by
      rw [hist,List.reverse_cons]; exact List.prefix_append_of_prefix pre
    dsimp only
    congr 1
    funext val
    exact ih sub more _ _ val

private theorem side_mem {cs id t} (hit : side? cs id = some t) : t ∈ cs := by
  unfold side? at hit
  split at hit <;> try contradiction
  rename_i h
  cases hit
  exact List.mem_of_mem_filter (h ▸ List.mem_cons_self)

private theorem query_root (cmp : Cmp CanonicalRule3Key) (endCmp : Cmp CanonicalBranchKey)
    (m : RawMolecule) (r a b : Nat) :
    query cmp endCmp m r [] .auxiliary a b = query cmp endCmp m r [] .construction a b := by
  cases found : coreTree? m r [] with
  | none => simp [query,found]
  | some view =>
    have gen : RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot r) = some view := by
      obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp found
      exact (Option.bind_eq_some_iff.mp more).choose_spec.2
    have src := tree_root gen
    have arm (id : Nat) :
      (do let t ← side? (children view) id
          build cmp m (distance? .auxiliary view [r]) (fun _ _ _ => some none) (2*m.atomCount+3) 1 view t none) =
      (do let t ← side? (children view) id
          build cmp m (distance? .construction view [r]) (fun _ _ _ => some none) (2*m.atomCount+3) 1 view t none) := by
      cases side : side? (children view) id with
      | none => rfl
      | some t =>
        obtain ⟨_,q,_,hist,sub⟩ := next_generated gen (side_mem side)
        have pre : [r] <+: q.history.reverse := by simp [hist,canonicalCenterRoot]
        exact build_root sub pre _ _ _ _ _ _ _
    simpa [query,found,RingTwoSidedDonors.follow?,RingDonorCentroid.Cursor.sides,src,canonicalCenterRoot,guard] using
      congrArg₂ (fun (x y : Option CanonicalRule3Key) => do
        let l ← x
        let z ← y
        endCmp l.constitutional z.constitutional) (arm a) (arm b)

/-- Both distance choices agree even when a comparison refuses. -/
theorem certified_root (m : RawMolecule) (r a b : Nat) :
    certified m r [] .auxiliary a b = certified m r [] .construction a b :=
  query_root _ _ m r a b

theorem policy_root (p : RingMixedPrecedence.Policy) (m : RawMolecule) (r a b : Nat) :
    under p m r [] .auxiliary a b = under p m r [] .construction a b :=
  query_root _ _ m r a b

theorem ranks_root (m : RawMolecule) (r : Nat) :
    RingMixedLigandOrder.ranks? m r [] .auxiliary = RingMixedLigandOrder.ranks? m r [] .construction :=
  congrArg (rank? m r []) (funext fun a => funext fun b => certified_root m r a b)

theorem hand_root (m : RawMolecule) (g : SpatialConfiguration) (r : Nat) :
    hand? m g r [] .auxiliary = hand? m g r [] .construction := by
  simp only [hand?,ranks_root]

/-- A single certified primary hand covers both origin metrics and every
mixed-slot policy on the same molecular graph and coordinates. -/
theorem primary_hand {m g r h} (ok : hand? m g r [] .construction = some h)
    (p : RingMixedPrecedence.Policy) (metric : Metric) :
    ((policyRanks? p m r [] metric).bind
      (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?))) = some h := by
  cases metric with
  | construction => exact hand_all ok p
  | auxiliary => exact hand_all ((hand_root m g r).trans ok) p

end TetraStereo.Engine.RingMixedPrimary
assert_kernel_only TetraStereo.Engine.RingMixedPrimary.certified_root
assert_kernel_only TetraStereo.Engine.RingMixedPrimary.policy_root
assert_kernel_only TetraStereo.Engine.RingMixedPrimary.ranks_root
assert_kernel_only TetraStereo.Engine.RingMixedPrimary.hand_root
assert_kernel_only TetraStereo.Engine.RingMixedPrimary.primary_hand
