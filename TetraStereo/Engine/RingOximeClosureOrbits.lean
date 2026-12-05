import TetraStereo.Engine.RingOximeClosureExact

/-! Covariance of a constitutional metric policy on rooted occurrence paths. -/
namespace TetraStereo.Engine.RingOximeClosureOrbits
open RingAuxiliaryClosureChoice (Metric)

open OneCenter RawMolecule
open LocalizedGenericMarkedRecalculation (Geometry mirror)
open RingOximeClosureChoices (Reading)
open private compileDonorArm? source children coreTree? saturatedArmKey? from TetraStereo.Engine.RingAlkeneAuxiliary

abbrev Path := List Nat

/-- An allowed exchange acts on the full address, including both the root and focus. -/
def Step (generators : List (Nat → Nat)) (p q : Path) : Prop :=
  ∃ f ∈ generators, p.map f = q

def Covariant (generators : List (Nat → Nat)) (policy : Path → Metric) : Prop :=
  ∀ p q, Step generators p q → policy p = policy q

/-- A choice depends only on the rooted path up to the supplied graph
exchanges exactly when it respects each generator. -/
theorem covariant_iff_factors {gens policy} : Covariant gens policy ↔
    ∃ select : Quot (Step gens) → Metric, ∀ p, policy p = select (Quot.mk _ p) := by
  constructor
  · intro h
    exact ⟨Quot.lift policy (fun _ _ edge => h _ _ edge),fun _ => rfl⟩
  · rintro ⟨select,rep⟩ p q edge
    exact (rep p).trans ((congrArg select (Quot.sound edge)).trans (rep q).symm)

theorem orbit_eq {generators policy} (h : Covariant generators policy) {p q}
    (joined : Relation.EqvGen (Step generators) p q) : policy p = policy q := by
  induction joined with
  | rel _ _ edge => exact h _ _ edge
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- Finite subset of the orbit; extra generators or rounds are unnecessary once
all disputed paths have been covered. -/
def reachable (gens : List (Nat → Nat)) (anchor : Path) : Nat → List Path
  | 0 => [anchor]
  | d+1 =>
    let prior := reachable gens anchor d
    (prior ++ prior.flatMap (fun p => gens.map (fun f => p.map f))).dedup

theorem reachable_eq {gens policy} (h : Covariant gens policy) (d) {p anchor}
    (mem : p ∈ reachable gens anchor d) : policy p = policy anchor := by
  induction d generalizing p with
  | zero =>
    have := List.mem_singleton.mp mem
    subst p
    rfl
  | succ d ih =>
    simp only [reachable,List.mem_dedup,List.mem_append,List.mem_flatMap,List.mem_map] at mem
    rcases mem with prev | ⟨q,hq,f,hf,rfl⟩
    · exact ih prev
    · exact (h q _ ⟨f,hf,rfl⟩).symm.trans (ih hq)

/-- A disputed site outside the inventoried paths cannot supply a metric. -/
def restrictPolicy (paths : List Path) (policy : Path → Metric) (p : Path) : Option Metric :=
  if p ∈ paths then some (policy p) else none

theorem restrict_eq {gens policy} (h : Covariant gens policy) (anchor d) :
    restrictPolicy (reachable gens anchor d) policy =
      restrictPolicy (reachable gens anchor d) (fun _ => policy anchor) := by
  funext p
  by_cases mem : p ∈ reachable gens anchor d
  · simp [restrictPolicy,mem,reachable_eq h d mem]
  · simp [restrictPolicy,mem]

def consensus? {α : Type} [DecidableEq α] (paths : List Path)
    (read : (Path → Option Metric) → Option α) : Option α := do
  let a ← read (restrictPolicy paths (fun _ => .construction))
  guard (read (restrictPolicy paths (fun _ => .auxiliary)) == some a)
  return a

/-- Quantifies over every relabelling-covariant two-metric policy, even if
that policy takes different values elsewhere in the molecular digraph. -/
theorem consensus_iff {α : Type} [DecidableEq α] {gens anchor d}
    {read : (Path → Option Metric) → Option α} {k} :
    consensus? (reachable gens anchor d) read = some k ↔
      ∀ policy, Covariant gens policy → read (restrictPolicy (reachable gens anchor d) policy) = some k := by
  have both : consensus? (reachable gens anchor d) read = some k ↔
      read (restrictPolicy (reachable gens anchor d) (fun _ => .construction)) = some k ∧
      read (restrictPolicy (reachable gens anchor d) (fun _ => .auxiliary)) = some k := by
    simp [consensus?,Option.bind_eq_some_iff,guard]
  rw [both]
  constructor
  · rintro ⟨a,b⟩ policy h
    rw [restrict_eq h]
    cases policy anchor
    · exact a
    · exact b
  · intro all
    exact ⟨all _ (fun _ _ _ => rfl),all _ (fun _ _ _ => rfl)⟩

/-- Verify an involution of the labelled undirected graph with the C=N
endpoints fixed and the two compared rays preserved as a set. -/
def preserves (m : RawMolecule) (i n left right : Nat) (f : Nat → Nat) : Bool :=
  f i == i && f n == n &&
    ((f left == left && f right == right) || (f left == right && f right == left)) &&
    (List.range m.atomCount).all fun x => f x < m.atomCount && f (f x) == x &&
      m.atomAt? (f x) == m.atomAt? x && (List.range m.atomCount).all fun y =>
        m.bondOrder (f x) (f y) == m.bondOrder x y

def readView? (m : RawMolecule) (i left right : Nat) (g : Geometry) (v : CanonicalSourceTree)
    (policy : Path → Option Metric) : Option Reading := do
  let site := fun t => do
    let a ← RingOximeClosureChoices.site? m i v t .construction
    let b ← RingOximeClosureChoices.site? m i v t .auxiliary
    if a == b then return a
    match ← policy (source t).history.reverse with
    | .construction => return a
    | .auxiliary => return b
  let arm := fun ray => compileDonorArm? m v (fun _ _ _ => some none) ray (fun t _ => site t)
  let l ← arm left
  let r ← arm right
  let depth := m.atomCount+2
  return (← RingAlkeneDonors.compareTrees? depth l r g, ← RingAlkeneDonors.compareTrees? depth l r (mirror g))

/-- Require the same native result in both imine-copy projections. -/
def readRaw? (m : RawMolecule) (i n left right : Nat) (g : Geometry) (policy : Path → Option Metric) : Option Reading := do
  guard (m.atoms.all (fun a => a.tetrahedral?.isNone) &&
    (m.bonds.map RawBond.edgeKey).Nodup && m.bonds.all fun b =>
      b.source < m.atomCount && b.target < m.atomCount && b.source != b.target &&
        (b.kind == .single || b.kind == .double))
  let a ← saturatedArmKey? m i left
  let b ← saturatedArmKey? m i right
  guard (compareCanonicalBranchKeys? a b == some .eq)
  let tree ← coreTree? m i [(i,n)]
  RingCoreCopies.projectionConsensus? [(i,n)] tree (fun v => readView? m i left right g v policy)

def raw? (m : RawMolecule) (i n left right : Nat) (g : Geometry)
    (gens : List (Nat → Nat)) (anchor : Path) (rounds : Nat) : Option Reading := do
  guard (anchor.all (· < m.atomCount) && gens.all (preserves m i n left right))
  consensus? (reachable gens anchor rounds) (readRaw? m i n left right g)

theorem raw_iff {m i n left right g gens anchor rounds k} :
    raw? m i n left right g gens anchor rounds = some k ↔
      (∀ a ∈ anchor, a < m.atomCount) ∧ (∀ f ∈ gens, preserves m i n left right f = true) ∧
      ∀ policy, Covariant gens policy →
        readRaw? m i n left right g (restrictPolicy (reachable gens anchor rounds) policy) = some k := by
  constructor
  · intro hit
    unfold raw? at hit
    obtain ⟨_,checked,common⟩ := Option.bind_eq_some_iff.mp hit
    have checks : (∀ a ∈ anchor, a < m.atomCount) ∧ (∀ f ∈ gens, preserves m i n left right f = true) := by
      simpa [guard] using checked
    exact ⟨checks.1,checks.2,consensus_iff.mp common⟩
  · rintro ⟨nodes,exchanges,all⟩
    have valid : (anchor.all (· < m.atomCount) && gens.all (preserves m i n left right)) = true := by
      simpa using And.intro nodes exchanges
    simpa only [raw?,valid,guard_true,pure_bind] using
      (consensus_iff.mpr all)

open private compile? from TetraStereo.Engine.RingCyclicOxime
open private side? pairing? from TetraStereo.Engine.RingMonoalkeneReport

/-- Opt-in joint report with explicit constitutional symmetry witnesses. -/
def configuration? (m : RawMolecule) (cfg : SpatialConfiguration) (u v : Nat)
    (gens : List (Nat → Nat)) (anchor : Path) (rounds : Nat) : Option RingOximeLikePair.Report := do
  guard (cfg.positions.length == m.atomCount)
  let (i,n) := if m.atomZAt u == 7 then (v,u) else (u,v)
  let f ← compile? m i n (fun _ _ _ _ => some [])
  let g := fun j => cfg.positions[j]?
  let (a,b) ← raw? m i n f.first f.second g gens anchor rounds
  let x ← side? g i n f.first f.oxygen
  let y ← side? g i n f.second f.oxygen
  let cis ← pairing? x (-x) y (-y)
  let bond ← RingOximeLikePair.measuredBond? a b cis
  let atom ← RingDonorGeometry.stableHand? m g 0 (if cis then f.orders.besideFirst else f.orders.besideSecond)
  return ⟨f.center,bond,atom⟩

/-- Candidate exchanges swap two heavy atoms together with their hydrogen
leaves. Every candidate passes the full labelled graph check before use. -/
def exchanges (m : RawMolecule) (i n first second : Nat) : List (Nat → Nat) := Id.run do
  let heavy := (List.range m.atomCount).filter fun j => m.atomZAt j != 1 && j != i && j != n
  let hydrogens := fun j => (m.writtenNeighbors j).filter (fun k => m.atomZAt k == 1)
  let mut gens := []
  for a in heavy do
    for b in heavy do
      if a < b && m.atomAt? a == m.atomAt? b then
        let ah := hydrogens a
        let bh := hydrogens b
        if ah.length == bh.length then
          let pairs := (a,b)::ah.zip bh
          let f := fun j => (pairs.findSome? fun (u,v) =>
            if j == u then some v else if j == v then some u else none).getD j
          if preserves m i n first second f then gens := f :: gens
  return gens

private def disputed? (m : RawMolecule) (i : Nat) (v : CanonicalSourceTree) :
    Nat → CanonicalSourceTree → Option (List Path)
  | 0,_ => none
  | d+1,t => do
    let a ← RingOximeClosureChoices.site? m i v t .construction
    let b ← RingOximeClosureChoices.site? m i v t .auxiliary
    let below ← (children t).mapM (disputed? m i v d)
    return (if a == b then [] else [(source t).history.reverse]) ++ below.flatten

/-- Discover the root address and symmetry witnesses from the raw molecule.
The actual assignment checks coverage again in every projection. -/
def automatic? (m : RawMolecule) (cfg : SpatialConfiguration) (u v : Nat) : Option RingOximeLikePair.Report := do
  let (i,n) := if m.atomZAt u == 7 then (v,u) else (u,v)
  let f ← compile? m i n (fun _ _ _ _ => some [])
  let tree ← coreTree? m i [(i,n)]
  let view := RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins []) tree
  let arms := (children view).filter fun t => !(source t).forcedLeaf &&
    ((source t).atom == f.first || (source t).atom == f.second)
  let paths := (← arms.mapM (disputed? m i view (m.atomCount+2))).flatten
  let gens := exchanges m i n f.first f.second
  configuration? m cfg u v gens (paths.head?.getD []) paths.length

end TetraStereo.Engine.RingOximeClosureOrbits
assert_kernel_only TetraStereo.Engine.RingOximeClosureOrbits.covariant_iff_factors
assert_kernel_only TetraStereo.Engine.RingOximeClosureOrbits.orbit_eq
assert_kernel_only TetraStereo.Engine.RingOximeClosureOrbits.raw_iff
assert_kernel_only TetraStereo.Engine.RingOximeClosureOrbits.configuration?
assert_kernel_only TetraStereo.Engine.RingOximeClosureOrbits.automatic?
