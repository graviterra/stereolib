import PartnerCompiledOrder
import TetraStereo.OneCenter.ConstitutionAutomorphismSemantics

/-! Finite, independently sorted nuclear-charge observations certify the
four physical donor priorities of the alkene compiler. -/
namespace OpeningPriorityCertificate
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingAlkeneAuxiliary
open private incidentAt? source forwardTree tetraOrderIn? from TetraStereo.Engine.RingAlkeneAuxiliary
open private stack singleton instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
open private leaf from TetraStereo.Engine.RingAlkeneLocality
open private assemble_layers from PartnerNuclearLayers
open private strict_take from TetraStereo.Engine.RingCoreDistance
open private recover_sort from TetraStereo.Examples.CumuleneRingDonorOrder
open private decode sort_map decoded beforeRow projectRow chargeCmp from PartnerCompiledOrder
attribute [local instance] instTransCmpTableCompareTable

/-- Fuel zero observes the attachment atom. Each further step ranks just
the visible child tables and retains the parent address of every entry. -/
def nuclear (m : RawMolecule) : Nat → RingEndocyclicCoreCut.Tree → Table
  | 0,.node a _ => singleton (m.atomZAt a)
  | f+1,.node a cs => stack (m.atomZAt a) (cs.map (nuclear m f))

theorem nuclear_key (m : RawMolecule) (f : Nat) (t : RingEndocyclicCoreCut.Tree) :
    nuclear m f t = mapCanonicalAtomicLayers (RingAlkeneLocality.atomicLayers m f t) := by
  induction f generalizing t with
  | zero =>
    obtain ⟨a,cs⟩ := t
    change [[([], (m.atomZAt a : ℚ))]] = _
    simp [RingAlkeneLocality.atomicLayers,leaf,mapCanonicalAtomicLayers,
      mapCanonicalAtomicLayer,canonicalAtomicEntryValue,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]
  | succ f ih =>
    obtain ⟨a,cs⟩ := t
    simp only [nuclear,RingAlkeneLocality.atomicLayers,assemble_layers,List.map_map]
    exact congrArg (stack _) (cs.map_congr_left (fun t _ => ih t))

theorem nuclear_prefix (m : RawMolecule) {d f : Nat} (within : d ≤ f) (t : RingEndocyclicCoreCut.Tree) :
    (nuclear m f t).take (d+1) = nuclear m d t := by
  induction d generalizing f t with
  | zero =>
    obtain ⟨a,cs⟩ := t
    cases f <;> rfl
  | succ d ih =>
    obtain ⟨a,cs⟩ := t
    cases f with
    | zero => omega
    | succ f =>
      simp only [nuclear,PartnerSortedContexts.stack_take,List.map_map]
      exact congrArg (stack _) (cs.map_congr_left (fun t _ => ih (by omega) t))

private def ranked? {α : Type} (key : α → Table) (id : α → Nat) (xs : List α) : Option (List Nat) := do
  let [a,b,c,d] := sortDescBy (fun a b => compareTable (key a) (key b) != Ordering.lt) xs | none
  guard (compareTable (key a) (key b) == Ordering.gt && compareTable (key b) (key c) == Ordering.gt &&
    compareTable (key c) (key d) == Ordering.gt)
  return [id a,id b,id c,id d]

private theorem rank_lift {α : Type} {short full : α → Table} (id : α → Nat) (xs : List α)
    (lift : ∀ a b, compareTable (short a) (short b) = .gt → compareTable (full a) (full b) = .gt)
    {ids} (read : ranked? short id xs = some ids) : ranked? full id xs = some ids := by
  let leS := fun a b => compareTable (short a) (short b) != Ordering.lt
  let leF := fun a b => compareTable (full a) (full b) != Ordering.lt
  have perm := sortDescBy_perm leS xs
  generalize eq : sortDescBy leS xs = ys at perm
  unfold ranked? at read
  change (do
    let [a,b,c,d] := sortDescBy leS xs | none
    guard (compareTable (short a) (short b) == Ordering.gt && compareTable (short b) (short c) == Ordering.gt &&
      compareTable (short c) (short d) == Ordering.gt)
    return [id a,id b,id c,id d]) = some ids at read
  rw [eq] at read
  rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩ <;> try contradiction
  have adj : (compareTable (short a) (short b) = .gt ∧ compareTable (short b) (short c) = .gt) ∧
      compareTable (short c) (short d) = .gt := by
    by_contra no
    simp [guard,no] at read
  obtain ⟨⟨ab,bc⟩,cd⟩ := adj
  simp [ab,bc,cd] at read
  subst ids
  have ab' := lift _ _ ab
  have bc' := lift _ _ bc
  have cd' := lift _ _ cd
  have ac := Std.TransCmp.gt_trans ab' bc'
  have bd := Std.TransCmp.gt_trans bc' cd'
  have ad := Std.TransCmp.gt_trans ac cd'
  have ordered : [a,b,c,d].Pairwise (fun x y => compareTable (full x) (full y) = .gt) := by
    simp [List.pairwise_cons,ab',ac,ad,bc',bd,cd']
  have sorted := recover_sort leF xs _ perm.symm (ordered.imp (by
    intro x y gt
    have rev := Std.OrientedCmp.eq_swap (cmp := compareTable) (a := full y) (b := full x)
    simp [leF,rev,gt]))
  unfold ranked?
  dsimp only [leF] at sorted
  simp [sorted,ab',bc',cd']

structure View where
  mol : RawMolecule
  tree : CanonicalSourceTree
  donor : CanonicalBranchNode

def View.budget (v : View) := 2*v.mol.atomCount+3

/-- The horizon is the number of spheres. It is clamped at the production
reader's fuel. Zero spheres cannot establish a strict priority. -/
def View.atDepth? (v : View) (h : Nat) : Option (List Nat) := do
  let sides ← incidentAt? v.donor.history.reverse.tail none v.tree
  let key := fun t => match h with
    | 0 => []
    | d+1 => nuclear v.mol (min d v.budget) (forwardTree t)
  ranked? key (fun t => (source t).atom) sides

def View.full? (v : View) := tetraOrderIn? v.mol v.tree v.donor

private theorem full_rank (v : View) :
    v.full? = (incidentAt? v.donor.history.reverse.tail none v.tree).bind (fun sides =>
      ranked? (fun t => nuclear v.mol v.budget (forwardTree t)) (fun t => (source t).atom) sides) := by
  unfold View.full? tetraOrderIn?
  cases found : incidentAt? _ _ _ with
  | none => rfl
  | some ss =>
    let raw := fun (u : CanonicalSourceTree) =>
      ((source u).atom,RingAlkeneLocality.atomicLayers v.mol v.budget (forwardTree u))
    let key := fun t => nuclear v.mol v.budget (forwardTree t)
    let row := fun (t : CanonicalSourceTree) => ((source t).atom,key t)
    let le := fun x y => compareTable (key x) (key y) != Ordering.lt
    have mapped := sort_map row le beforeRow (fun _ _ => rfl) ss
    have dec := decoded (ss.map raw)
    simp only [List.map_map] at dec
    have same : (ss.map (fun u => ((raw u).1,mapCanonicalAtomicLayers (raw u).2))) = ss.map row :=
      ss.map_congr_left (fun t _ => Prod.ext rfl (nuclear_key ..).symm)
    change decode chargeCmp (sortDescBy _ (ss.map raw)) =
      decode compareTable (sortDescBy beforeRow (ss.map (fun u => ((raw u).1,mapCanonicalAtomicLayers (raw u).2)))) at dec
    rw [same,← mapped] at dec
    have right : ranked? key (fun t => (source t).atom) ss =
        decode compareTable ((sortDescBy le ss).map row) := by
      unfold ranked?
      dsimp only [le]
      generalize sortDescBy (fun a b => compareTable (key a) (key b) != Ordering.lt) ss = xs
      rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩ <;> rfl
    simp only [bind,Option.bind_some]
    rw [← right] at dec
    generalize eq : sortDescBy (fun (a b : Nat × RingAlkeneLocality.Layers) => chargeCmp a.2 b.2 != Ordering.lt) (ss.map raw) = xs at dec
    dsimp only [raw,View.budget] at eq
    rw [eq]
    rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩ <;> exact dec

/-- Once three adjacent comparisons are strict, additional spheres preserve
all four physical atom IDs in the same priority order. -/
theorem View.monotone (v : View) {h k : Nat} (grow : h ≤ k) {ids}
    (seen : v.atDepth? h = some ids) : v.atDepth? k = some ids := by
  obtain ⟨ss,walk,order⟩ := Option.bind_eq_some_iff.mp seen
  apply Option.bind_eq_some_iff.mpr
  refine ⟨ss,walk,rank_lift _ _ ?_ order⟩
  intro a b gt
  cases h with
  | zero => contradiction
  | succ h =>
    cases k with
    | zero => omega
    | succ k =>
      have within : min h v.budget ≤ min k v.budget := by omega
      let deeper := fun t => nuclear v.mol (min k v.budget) (forwardTree t)
      let n := min h v.budget + 1
      have sub (t) : (deeper t).take n = nuclear v.mol (min h v.budget) (forwardTree t) :=
        nuclear_prefix v.mol within _
      change compareTable (deeper a) (deeper b) = .gt
      have strict : compareTable ((deeper a).take n) ((deeper b).take n) = .gt := by
        simpa only [sub] using gt
      exact (strict_take _ n _ _ (by rw [show ((deeper a).take n).compareLex _ ((deeper b).take n) = .gt from strict]; decide)).trans strict

theorem View.saturated (v : View) {d : Nat} (enough : v.budget ≤ d) : v.atDepth? (d+1) = v.full? := by
  rw [full_rank]
  simp only [View.atDepth?,Nat.min_eq_right enough]
  rfl

theorem View.sound (v : View) {h ids} (seen : v.atDepth? h = some ids) : v.full? = some ids := by
  let d := max h v.budget
  rw [← v.saturated (d := d) (Nat.le_max_right ..)]
  exact v.monotone (Nat.le_succ_of_le (Nat.le_max_left ..)) seen

/-- The supplied atom correspondence only needs to be meaningful on the four
neighbours. Verify both physical inventories before accepting a transfer. -/
def compareOrders? (v w : View) (toRing : Nat → Nat) (ring opened : Option (List Nat)) : Option Bool := do
  let r ← ring
  let o ← opened
  let mapped := o.map toRing
  guard (r.Nodup && o.Nodup && r.isPerm (v.mol.writtenNeighbors v.donor.atom) &&
    o.isPerm (w.mol.writtenNeighbors w.donor.atom) && mapped.isPerm r)
  return mapped == r

/-- True certifies agreement and false certifies a strict disagreement.
An incomplete ranking or invalid neighbour correspondence gives no verdict. -/
def certificate? (v w : View) (toRing : Nat → Nat) (h : Nat) :=
  compareOrders? v w toRing (v.atDepth? h) (w.atDepth? h)

theorem persists {v w : View} {toRing : Nat → Nat} {h k verdict} (grow : h ≤ k)
    (ok : certificate? v w toRing h = some verdict) : certificate? v w toRing k = some verdict := by
  cases a : v.atDepth? h with
  | none => simp [certificate?,compareOrders?,a] at ok
  | some x =>
    cases b : w.atDepth? h with
    | none => simp [certificate?,compareOrders?,a,b] at ok
    | some y => simpa only [certificate?,a,b,v.monotone grow a,w.monotone grow b] using ok

/-- Necessary and sufficient for any finite verdict, including disagreement. -/
theorem certificate_iff (v w : View) (toRing : Nat → Nat) (verdict : Bool) :
    (∃ h, certificate? v w toRing h = some verdict) ↔
      compareOrders? v w toRing v.full? w.full? = some verdict := by
  constructor
  · rintro ⟨h,ok⟩
    cases a : v.atDepth? h with
    | none => simp [certificate?,compareOrders?,a] at ok
    | some x =>
      cases b : w.atDepth? h with
      | none => simp [certificate?,compareOrders?,a,b] at ok
      | some y => simpa only [certificate?,a,b,v.sound a,w.sound b] using ok
  · intro ok
    let d := max v.budget w.budget
    refine ⟨d+1,?_⟩
    unfold certificate?
    rw [v.saturated (d := d) (Nat.le_max_left ..), w.saturated (d := d) (Nat.le_max_right ..)]
    exact ok

/-- Two successive reads certify the entire response at every depth. -/
theorem threshold {v w : View} {toRing : Nat → Nat} {n verdict}
    (tie : certificate? v w toRing n = none) (strict : certificate? v w toRing (n+1) = some verdict)
    (h : Nat) : certificate? v w toRing h = if n < h then some verdict else none := by
  split
  · exact persists (by omega) strict
  · cases e : certificate? v w toRing h with
    | none => rfl
    | some b => have := persists (k := n) (by omega) e; simp [tie] at this

end OpeningPriorityCertificate
assert_kernel_only OpeningPriorityCertificate.nuclear_key
assert_kernel_only OpeningPriorityCertificate.nuclear_prefix
assert_kernel_only OpeningPriorityCertificate.View.monotone
assert_kernel_only OpeningPriorityCertificate.View.sound
assert_kernel_only OpeningPriorityCertificate.persists
assert_kernel_only OpeningPriorityCertificate.certificate_iff
assert_kernel_only OpeningPriorityCertificate.threshold
