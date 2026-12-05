import TetraStereo.Engine.RingMixedPolicySearch

/-! Exact attainable ligand orders, strict tetrahedral ranks and primary or
auxiliary hands over all global mixed real/duplicate policies at a fixed metric. -/
namespace TetraStereo.Engine.RingMixedPolicyReport
open OneCenter RawMolecule RingAuxiliaryClosureChoice RingMixedPrecedence
open RingMixedPolicySearch RingMixedPolicySearch.Program
open private source children cut coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private cmp3 insert sort side? query rank? from TetraStereo.Engine.RingMixedLigandOrder

private abbrev PCmp (α : Type) := α → α → Attempt Ordering

private def push (cmp : PCmp α) (a : α) : List α → Attempt (List α)
  | [] => .done (some [a])
  | b::bs => feed (cmp a b) fun o =>
    if o == .lt then feed (push cmp a bs) fun xs => .done (some (b::xs))
    else .done (some (a::b::bs))

private def arrange (cmp : PCmp α) : List α → Attempt (List α)
  | [] => .done (some [])
  | a::as => feed (arrange cmp as) (push cmp a)

private theorem run_push (p : Policy) (cmp : PCmp α) (a : α) (bs : List α) :
    (push cmp a bs).run p = insert (fun u v => (cmp u v).run p) a bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change _ = ((cmp a b).run p).bind (fun o => if o == .lt then
      (insert (fun u v => (cmp u v).run p) a bs).bind (fun xs => some (b::xs))
      else some (a::b::bs))
    simp only [push,run_feed]
    cases h : (cmp a b).run p with
    | none => rfl
    | some o => cases o <;> simp [run_feed,ih,Program.run]

private theorem run_arrange (p : Policy) (cmp : PCmp α) (as : List α) :
    (arrange cmp as).run p = sort (fun a b => (cmp a b).run p) as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [arrange,sort,run_feed,run_push,ih,Option.bind_eq_bind]

private def traverse (fn : α → Attempt β) : List α → Attempt (List β)
  | [] => .done (some [])
  | a::as => feed (fn a) fun b => feed (traverse fn as) fun bs => .done (some (b::bs))

private theorem run_traverse (p : Policy) (fn : α → Attempt β) (as : List α) :
    (traverse fn as).run p = as.mapM (fun a => (fn a).run p) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [traverse,run_feed,ih,List.mapM_cons,Program.run,Option.bind_eq_bind]

private def siblings (x y : CanonicalRule3Key) := feed (compareKeys x.constitutional y.constitutional)
  fun o => Program.done (some (o.then (compareSparseCanonicalLayers compare x.rule3 y.rule3)))

private theorem run_siblings (p : Policy) (x y : CanonicalRule3Key) :
    (siblings x y).run p = cmp3 (RingMixedLigandOrder.byPolicy? p) x y := by
  simp only [siblings,run_feed,run_keys,cmp3]
  cases RingMixedLigandOrder.byPolicy? p x.constitutional y.constitutional <;> rfl

private def branch (m : RawMolecule) (dist : Nat → CanonicalBranchNode → Option Nat) :
    Nat → Nat → CanonicalSourceTree → CanonicalSourceTree → Attempt CanonicalRule3Key
  | 0,_,_,_ => .done none
  | k+1,s,back,t =>
    feed (traverse (fun child => branch m dist k (s+1) (cut t child (some back)) child) (children t)) fun ks =>
      feed (.done (m.canonicalRootKeyAuthoritativeWithRule1b? (dist s) (source t) true)) fun root =>
        feed (arrange siblings ks) fun ranked => .done (some (assembleCanonicalRule3Key root none ranked))

private theorem run_branch (p : Policy) (m dist k s back t) :
    (branch m dist k s back t).run p =
    RingMixedLigandOrder.build (cmp3 (RingMixedLigandOrder.byPolicy? p)) m dist
      (fun _ _ _ => some none) k s back t none := by
  induction k generalizing s back t with
  | zero => rfl
  | succ k ih =>
    simp only [branch,run_feed,run_traverse,run_arrange,run_siblings,ih,Program.run,
      RingMixedLigandOrder.build,Option.bind_eq_bind,Option.bind_some]
    rfl

/-- Symbolic evaluation of the two incident components on the retained tree.
An empty result from the underlying reader is a terminal outcome as well. -/
def pair (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric) (left right : Nat) :
    Attempt Ordering := Id.run do
  let some view := coreTree? m root [] | return .done none
  let some c := RingTwoSidedDonors.follow? path ⟨view,none⟩ | return .done none
  unless (source c.tree).provenance == CanonicalNodeProvenance.realAtom do return .done none
  let arm := fun a => feed (.done (side? c.sides a)) fun t =>
    branch m (distance? metric view (source c.tree).history) (2*m.atomCount+3) 1 view t
  return feed (arm left) fun x => feed (arm right) fun y => compareKeys x.constitutional y.constitutional

theorem run_pair (p : Policy) (m root path metric a b) :
    (pair m root path metric a b).run p = RingMixedLigandOrder.under p m root path metric a b := by
  unfold RingMixedLigandOrder.under query pair
  cases h : coreTree? m root [] with
  | none => simp [Program.run]
  | some v =>
    cases hc : RingTwoSidedDonors.follow? path ⟨v,none⟩ with
    | none => simp [hc,Program.run]
    | some c =>
      by_cases live : (source c.tree).provenance = CanonicalNodeProvenance.realAtom <;>
        simp [hc,live,Program.run,run_feed,run_branch,run_keys,Option.bind_eq_bind,guard]

theorem pair_exact (m root path metric a b o) :
    o ∈ (pair m root path metric a b).outcomes ↔ ∃ p, RingMixedLigandOrder.under p m root path metric a b = o := by
  simp only [outcomes_exact,run_pair]

private def every (pred : α → Program Bool) : List α → Program Bool
  | [] => .done true
  | a::as => (pred a).bind fun b => if b then every pred as else .done false

private theorem run_every (p : Policy) (pred : α → Program Bool) (as : List α) :
    (every pred as).run p = as.all (fun a => (pred a).run p) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [every,run_bind,List.all_cons]
    cases (pred a).run p <;> simp [ih,Program.run]

private def strict (cmp : PCmp α) : List α → Program Bool
  | [] => .done true
  | a::as => (every (fun b => (cmp a b).bind fun o => .done (o == some .gt)) as).bind
      fun ok => if ok then strict cmp as else .done false

private theorem run_strict (p : Policy) (cmp : PCmp α) (as : List α) :
    (strict cmp as).run p = true ↔ as.Pairwise (fun a b => (cmp a b).run p = some .gt) := by
  induction as with
  | nil => simp [strict,Program.run]
  | cons a as ih =>
    simp only [strict,run_bind,run_every,Program.run,List.pairwise_cons]
    split <;> simp_all [Program.run]

def ranks (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric) : Attempt (List Nat) := Id.run do
  let site := path.getLast?.getD root
  let ns := m.writtenNeighbors site
  unless m.atomZAt site == 6 && ns.length == 4 && decide ns.Nodup do return .done none
  let cmp := pair m root path metric
  return feed (arrange cmp ns) fun ranked =>
    (strict cmp ranked).bind fun ok => .done (if ok then some ranked else none)

theorem run_ranks (p : Policy) (m root path metric) :
    (ranks m root path metric).run p = RingMixedLigandOrder.policyRanks? p m root path metric := by
  unfold ranks RingMixedLigandOrder.policyRanks? rank?
  dsimp only
  split
  · simp_all [Program.run,run_arrange,run_pair,guard,run_strict]
    congr 1
    funext xs
    split <;> rfl
  · simp_all [Program.run,guard]
    split <;> simp_all

theorem ranks_exact (m root path metric ids) :
    ids ∈ (ranks m root path metric).outcomes ↔ ∃ p,
      RingMixedLigandOrder.policyRanks? p m root path metric = ids := by
  simp only [outcomes_exact,run_ranks]

def hand (m : RawMolecule) (g : SpatialConfiguration) (root : Nat) (path : List Nat) (metric : Metric) :
    Attempt RS := feed (ranks m root path metric) fun ids =>
      .done (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) ids)

theorem hands_exact (m g root path metric h) :
    h ∈ (hand m g root path metric).outcomes ↔ ∃ p,
      ((RingMixedLigandOrder.policyRanks? p m root path metric).bind
        (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?))) = h := by
  simp only [outcomes_exact,hand,run_feed,run_ranks,Program.run]

end TetraStereo.Engine.RingMixedPolicyReport
assert_kernel_only TetraStereo.Engine.RingMixedPolicyReport.pair_exact
assert_kernel_only TetraStereo.Engine.RingMixedPolicyReport.run_ranks
assert_kernel_only TetraStereo.Engine.RingMixedPolicyReport.hands_exact
