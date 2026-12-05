import TetraStereo.Engine.RingConstitutionalRoutes
import TetraStereo.Engine.RingAlkeneAuxiliary

/-! Occurrence-relative Rule 3 on simple histories ending at an alkene endpoint. -/
namespace TetraStereo.Engine.RingRule3Routes
open OneCenter RawMolecule RingAlkeneAuxiliary RingRoutePriorityBounds
open private incidentAt? exterior? comparisonRoot? rootedKey? pairedOrder? strict?
  observer observer_independent from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Keep the original tree for locating remote donor occurrences and the
rerooted endpoint view for comparing the two exterior arms. -/
def routeTrees? (m : RawMolecule) (p : Nat) : List Nat → Option (CanonicalSourceTree × CanonicalSourceTree)
  | [] => do
    let origin ← comparisonRoot? m p
    return (origin,origin)
  | r :: rs => do
    let origin ← comparisonRoot? m r
    let sides ← incidentAt? (rs ++ [p]) none origin
    let endpoint ← RingChemicalPriority.occurrence? m (r :: rs ++ [p])
    return (origin,.node endpoint (.ofList sides))

def constitution? (m : RawMolecule) (p a b : Nat) (past : List Nat) : Option Ordering := do
  guard (past.Nodup && !past.contains p && !past.contains a && !past.contains b)
  let key := fun v => if past.isEmpty then RingMonoalkeneReport.key? m p v
    else RingEndocyclicClosure.armKey? m (past ++ [p]) v
  return compareCanonicalBranchKeys (← key a) (← key b)

/-- With a nonempty history, constitutional keys and remote observations both
use the construction root at the first atom. An unavailable paired comparison
returns no rank. The empty history is the existing fresh-endpoint reader. -/
def rank? (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool) (p q : Nat) : List Nat → Option Rank
  | [] => endPriority? m read p q
  | r :: rs => do
    let (a,b) ← exterior? m p q
    let past := r :: rs
    let o ← constitution? m p a b past
    if o != .eq then return ← strict? a b none o
    let (_,t) ← routeTrees? m p past
    let u ← rootedKey? m read p a t
    let v ← rootedKey? m read p b t
    let (d,order) ← pairedOrder? u v
    strict? a b (some d) order

/-- The target bond cannot supply its own reference order, for any ancestry. -/
theorem rank_independent (m : RawMolecule) (f g : RingAlkeneAuxiliary.Frame → Option Bool) (p q : Nat)
    (away : AgreeAway p f g) (past : List Nat) : rank? m f p q past = rank? m g p q past := by
  cases past with
  | nil => exact endPriority_independent m p q f g away
  | cons r rs =>
    have same := observer_independent m f g p (frames m).length [] (fun v hn ht _ => away v hn ht)
    simp only [rank?,rootedKey?,same]

/-- A witness can be an opposing rank or an unresolved route. The caller
can inspect its full rank, including the first paired Rule 3 sphere. -/
def failure? (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool) (allowed base : List Nat)
    (p q a b : Nat) : Option (List Nat) :=
  findFailingRoute m allowed p a b (fun _ => false)
    (fun past => ((rank? m read p q past).map Rank.senior) = some a) base

theorem failure_spec {m read allowed base p q a b}
    (legal : IsRoute m allowed p a b base) :
    match failure? m read allowed base p q a b with
    | some past => IsRoute m allowed p a b past ∧ base <:+ past ∧
      ((rank? m read p q past).map Rank.senior) ≠ some a
    | none => ∀ past, IsRoute m allowed p a b past → base <:+ past →
      ((rank? m read p q past).map Rank.senior) = some a := by
  exact findFailingRoute_spec _ _ (by simp) base legal

/-- Check a proposed senior ligand against the other physical exterior ligand
on a supported double bond. Missing or conflicting geometry is reported on
its actual history. A malformed query is rejected before search. -/
inductive Report where
  | uniform
  | witness (past : List Nat) (result : Option Rank)
  deriving Repr, DecidableEq

def check? (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool)
    (allowed base : List Nat) (p q senior : Nat) : Option Report := do
  guard (RingAlkeneConfiguration.supportedWithIsotopes m && m.bondOrder p q == 2)
  let (a,b) ← exterior? m p q
  guard (senior == a || senior == b)
  let other := if senior == a then b else a
  guard (allowed.all (· < m.atomCount))
  letI legal : Decidable (IsRoute m allowed p senior other base) := by unfold IsRoute; infer_instance
  guard (decide (IsRoute m allowed p senior other base))
  match failure? m read allowed base p q senior other with
  | none => return .uniform
  | some past => return .witness past (rank? m read p q past)

end TetraStereo.Engine.RingRule3Routes
