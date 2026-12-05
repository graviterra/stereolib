import TetraStereo.Engine.RingEndocyclicClosure

/-! Ring-relative geometry and CIP readings at an individual endocyclic C=C,
including ordinary noncumulated polyenes. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingAlkeneConfiguration
open OneCenter
open BlueBookP93.Cyclic (CisTrans DoubleBondDescriptorPolicy MonocyclicDoubleBondPolicy)
open LocalizedGenericMarkedRecalculation (Geometry mirror)
open RingEndocyclicClosure (Alternatives descriptor)

/-- The valence and connectivity checks shared by the ring alkene readers.
The isotope predicate selects the mass data available to the caller. -/
private def supportedBy (acceptMass : AtomSpec → Bool) (m : RawMolecule) : Bool :=
  m.stereochemicalAdmissible? &&
    m.bonds.all (fun b => b.kind == .single ||
      (b.kind == .double && m.atomZAt b.source == 6 && m.atomZAt b.target == 6)) &&
    m.atoms.zipIdx.all fun (a,i) =>
      a.charge == 0 && !a.aromatic && acceptMass a && a.explicitHydrogens == 0 &&
      match a.element with
      | .C => m.incidentBondOrderSum i == 4 && (m.writtenNeighbors i).length ≥ 3
      | .O => m.incidentBondOrderSum i == 2
      | .H | .F | .Cl | .Br | .I => m.incidentBondOrderSum i == 1
      | _ => false

/-- Fully written neutral alicyclic C/H graphs, also allowing saturated O
and monovalent halogens in substituents. Each multiple bond is an isolated
or conjugated C=C. Aromatic spellings and cumulative segments are excluded. -/
def supported (m : RawMolecule) : Bool :=
  supportedBy (fun a => a.isotope?.isNone) m

/-- The Rule 2 reader uses the actual atom and isotope labels. Every explicit
isotope must have a mass in the same frozen table used to compile the key. -/
def supportedWithIsotopes (m : RawMolecule) : Bool :=
  supportedBy (fun a => a.isotope?.isNone || (RawMolecule.rule2MassPico? a.element a.isotope?).isSome) m

/-- No lookup of an explicitly specified isotope can reach the internal
zero-mass fallback on a graph admitted to the isotope-aware reader. -/
theorem explicit_mass_known {m : RawMolecule} (ok : supportedWithIsotopes m)
    {a : AtomSpec} {i : Nat} (row : (a,i) ∈ m.atoms.zipIdx) (explicit : a.isotope?.isSome) :
    (RawMolecule.rule2MassPico? a.element a.isotope?).isSome = true := by
  unfold supportedWithIsotopes supportedBy at ok
  simp only [Bool.and_eq_true] at ok
  have checked := List.all_eq_true.mp ok.2 (a,i) row
  cases h : a.isotope? with
  | none => simp [h] at explicit
  | some n => simpa only [h,Option.isNone_some,Bool.false_or] using
      (show a.isotope?.isNone || (RawMolecule.rule2MassPico? a.element a.isotope?).isSome from by
        simp only [Bool.and_eq_true] at checked; exact checked.1.1.2)

private def alternatePath? (m : RawMolecule) (p q : Nat) :
    Nat → List Nat → Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, seen, v =>
    if v == q then some (v::seen).reverse else
      ((m.writtenNeighbors v).filter fun w => !(v == p && w == q) && !seen.contains w).findSome?
        (alternatePath? m p q fuel (v::seen))

structure Frame where
  path : List Nat
  leftRing : Nat
  leftOther : Nat
  rightRing : Nat
  rightOther : Nat
  deriving DecidableEq, Repr

/-- The closing C=C and the ordered alternate path enumerate all edges of
the cycle. A double bond elsewhere in a substituent has no effect on this count. -/
def Frame.doubleCount (f : Frame) (m : RawMolecule) : Nat :=
  1 + (f.path.zip f.path.tail).countP (fun (a,b) => m.bondOrder a b == 2)

def Frame.Valid (f : Frame) (m : RawMolecule) (p q : Nat) : Prop :=
  RingEndocyclicReport.spansAfterCut m p q = true ∧ m.bondOrder p q = 2 ∧
  3 ≤ f.path.length ∧ f.path.head? = some p ∧ f.path.getLast? = some q ∧ f.path.Nodup ∧
  (f.path.all fun a => m.atomZAt a == 6) = true ∧
  f.path.IsChain (fun a b => m.bondOrder a b = 1 ∨ m.bondOrder a b = 2) ∧
  f.path[1]? = some f.leftRing ∧ f.path.reverse[1]? = some f.rightRing ∧
  [f.leftRing,f.leftOther].Perm ((m.writtenNeighbors p).erase q) ∧
  [f.rightRing,f.rightOther].Perm ((m.writtenNeighbors q).erase p)
instance (f : Frame) (m : RawMolecule) (p q : Nat) : Decidable (f.Valid m p q) := by
  unfold Frame.Valid
  infer_instance

def frame? (m : RawMolecule) (p q : Nat) : Option {f : Frame // f.Valid m p q} := do
  guard (m.bondOrder p q == 2)
  let path ← alternatePath? m p q (m.atomCount+1) [] p
  let l ← path[1]?
  let r ← path.reverse[1]?
  let [x] := ((m.writtenNeighbors p).erase q).erase l | none
  let [y] := ((m.writtenNeighbors q).erase p).erase r | none
  let f := Frame.mk path l x r y
  if h : f.Valid m p q then return ⟨f,h⟩
  none

def Frame.cis? (f : Frame) (g : Geometry) (p q : Nat) :=
  RingMonoalkeneReport.Exocyclic.cisArm? g p q f.leftRing f.leftOther f.rightRing f.rightOther

structure Ranks where
  leftFresh : Bool
  leftEntered : Bool
  rightFresh : Bool
  rightEntered : Bool
  deriving DecidableEq, Repr

/-- The flags refer to the two physical continuations of the ring. -/
def ranks? (m : RawMolecule) (p q : Nat) (f : Frame) : Option Ranks := do
  let l ← RingEndocyclicClosure.order? m p q
  let r ← RingEndocyclicClosure.order? m q p
  return ⟨l.val.pick l.val.fresh == f.leftRing,l.val.pick l.val.entered == f.leftRing,
    r.val.pick r.val.fresh == f.rightRing,r.val.pick r.val.entered == f.rightRing⟩

def Ranks.readings (r : Ranks) (cis : Bool) : Alternatives :=
  ⟨descriptor cis r.leftFresh r.rightFresh,descriptor cis r.leftEntered r.rightEntered,
   descriptor cis r.leftFresh r.rightEntered,descriptor cis r.leftEntered r.rightFresh⟩

/-- Switching priorities at exactly one alkene end exchanges the label for
any admissible geometry. This applies equally to polyenes and fixed small rings. -/
theorem cis_gives_E_iff (leftRing rightRing : Bool) :
    descriptor true leftRing rightRing = .E ↔ leftRing ≠ rightRing := by
  cases leftRing <;> cases rightRing <;> decide

/-- Comparator control for readers that suppress the multiple-bond duplicate
on a bond back to the current root. The formal comparison graph has the same
atoms, neighbours and hydrogen table. Only the selected axis order changes.
On an ordinary endocyclic C=C both other root bonds are single. -/
def withoutAxisPi (m : RawMolecule) (p q : Nat) : RawMolecule :=
  {m with bonds := m.bonds.map fun edge =>
    if (edge.source == p && edge.target == q) || (edge.source == q && edge.target == p)
    then {edge with kind := .single} else edge}

private def firstSenior? (m : RawMolecule) (p a b : Nat) : Option Bool := do
  let x ← RingEndocyclicClosure.armKey? m [p] a
  let y ← RingEndocyclicClosure.armKey? m [p] b
  match RingEndocyclicClosure.rule1a x y with
  | .gt => return true
  | .lt => return false
  | .eq => none

private def rootedReading? (graph : RawMolecule) (p q : Nat) (f : Frame) (cis : Bool) : Option AlkeneEZ := do
  let l ← firstSenior? graph p f.leftRing f.leftOther
  let r ← firstSenior? graph q f.rightRing f.rightOther
  return descriptor cis l r

def noAxisDuplicate? (m : RawMolecule) (p q : Nat) (f : Frame) (cis : Bool) : Option AlkeneEZ :=
  rootedReading? (withoutAxisPi m p q) p q f cis

/-- Rank each pair at its own endpoint, using the endpoint-rooted construction
of Custer §2.2 and the full written bond orders. Reports a geometric E/Z even
when the naming policy omits it. Both ends must separate under Rule 1a. -/
def endpointRootedBond? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option AlkeneEZ := do
  guard (supported m && g.positions.length == m.atomCount)
  let p := min i j
  let q := max i j
  let f := (← frame? m p q).val
  let cis ← f.cis? (fun a => g.positions[a]?) p q
  rootedReading? m p q f cis

theorem endpointRootedBond_swap (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    endpointRootedBond? m g i j = endpointRootedBond? m g j i := by
  unfold endpointRootedBond?
  rw [Nat.min_comm i j, Nat.max_comm i j]

/-- For straight alkyl and ring methylene sequences, the first unequal row
is exactly the earlier of the terminal methyl and the opposite alkene carbon.
Row zero is sphere II. Each arm's carbon at sphere I was already tied. -/
theorem first_rooted_difference (t k : Nat) :
    let alkyl := RingMonoalkeneReport.Exocyclic.chainProfile t [1,1,1]
    let ring := RingMonoalkeneReport.Exocyclic.chainProfile k [6,6,1]
    alkyl.take (min t k) = ring.take (min t k) ∧
      compare (alkyl.take (min t k + 1)) (ring.take (min t k + 1)) = .lt := by
  induction t generalizing k with
  | zero => cases k <;> exact ⟨rfl,rfl⟩
  | succ t ih =>
    cases k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k =>
      obtain ⟨tied,lt⟩ := ih k
      have step : min (t+1) (k+1) = min t k + 1 := by omega
      simp only [step, RingMonoalkeneReport.Exocyclic.chainProfile,
        List.replicate_succ, List.cons_append, List.take_succ_cons] at *
      exact ⟨congrArg _ tied,lt⟩

/-- At an H-bearing opposite endpoint the remaining ring-closure duplicate
and H give [6,1,0]. For k ring methylenes and L=t+1 carbons in a straight
pendant, that pendant wins exactly when L ≥ k+2. -/
theorem no_axis_duplicate_threshold (t k : Nat) :
    compare (RingMonoalkeneReport.Exocyclic.chainProfile t [1,1,1])
      (RingMonoalkeneReport.Exocyclic.chainProfile k [6,1,0]) =
        (if k < t then .gt else .lt) := by
  induction t generalizing k with
  | zero => cases k <;> rfl
  | succ t ih => cases k with
    | zero => rfl
    | succ k =>
      change compare (RingMonoalkeneReport.Exocyclic.chainProfile t [1,1,1])
        (RingMonoalkeneReport.Exocyclic.chainProfile k [6,1,0]) = _
      simpa using ih k

structure Report where
  frame : Frame
  policy : DoubleBondDescriptorPolicy
  ringGeometry? : Option CisTrans
  cip? : Option Alternatives
  withoutAxisDuplicate? : Option AlkeneEZ
  deriving DecidableEq, Repr

def Report.preferred? (r : Report) : Option RingEndocyclicReport.Reading := do
  match r.policy with
  | .permanentlyOmit => return .omitted
  | .requireEZ =>
    let a ← r.cip?
    guard (a.independent == a.bothEntered && a.independent == a.firstRoot &&
      a.independent == a.secondRoot && r.withoutAxisDuplicate? == some a.independent)
    return .assigned a.independent

private def measure (m : RawMolecule) (g : Geometry) (p q : Nat) (f : Frame)
    (policy : DoubleBondDescriptorPolicy) : Report :=
  let cis := f.cis? g p q
  ⟨f,policy,cis.map (fun c => if c then .cis else .trans),
    cis.bind (fun c => (ranks? m p q f).map fun rank => rank.readings c),
    cis.bind (noAxisDuplicate? m p q f)⟩

/-- Select the C=C by atom pair. Atom indices select a deterministic
coordinate frame only. The observed ring geometry survives a CIP disagreement
or a naming omission. An unusable geometry leaves both observations empty. -/
def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option Report := do
  guard (supported m && g.positions.length == m.atomCount)
  let p := min i j
  let q := max i j
  let f ← frame? m p q
  let policy ← MonocyclicDoubleBondPolicy f.val.path.length (f.val.doubleCount m)
  return measure m (fun a => g.positions[a]?) p q f.val policy

theorem swap (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    fromRaw? m g i j = fromRaw? m g j i := by
  unfold fromRaw?
  rw [Nat.min_comm i j,Nat.max_comm i j]

theorem reflection (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) :
    fromRaw? m ⟨g.positions.map CartesianPoint3.reflectX⟩ i j = fromRaw? m g i j := by
  let geom : Geometry := fun i => g.positions[i]?
  have coord : (fun i => (g.positions.map CartesianPoint3.reflectX)[i]?) = mirror geom := by
    funext i
    simp [geom,mirror]
  simp only [fromRaw?,List.length_map,coord,measure,Frame.cis?,RingMonoalkeneReport.Exocyclic.cis_mirror]
  rfl

theorem sound {m : RawMolecule} {g : SpatialConfiguration} {i j : Nat} {r : Report}
    (got : fromRaw? m g i j = some r) :
    r.frame.Valid m (min i j) (max i j) ∧
    MonocyclicDoubleBondPolicy r.frame.path.length (r.frame.doubleCount m) = some r.policy ∧
    r.ringGeometry? = (r.frame.cis? (fun a => g.positions[a]?) (min i j) (max i j)).map
      (fun c => if c then .cis else .trans) := by
  simp only [fromRaw?,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
  obtain ⟨_,_,f,_,policy,hp,out⟩ := got
  cases out
  exact ⟨f.property,hp,rfl⟩

end TetraStereo.Engine.RingAlkeneConfiguration
assert_kernel_only TetraStereo.Engine.RingAlkeneConfiguration.sound
assert_kernel_only TetraStereo.Engine.RingAlkeneConfiguration.swap
assert_kernel_only TetraStereo.Engine.RingAlkeneConfiguration.reflection
assert_kernel_only TetraStereo.Engine.RingAlkeneConfiguration.cis_gives_E_iff
assert_kernel_only TetraStereo.Engine.RingAlkeneConfiguration.no_axis_duplicate_threshold
assert_kernel_only TetraStereo.Engine.RingAlkeneConfiguration.endpointRootedBond_swap
assert_kernel_only TetraStereo.Engine.RingAlkeneConfiguration.first_rooted_difference

assert_kernel_only TetraStereo.Engine.RingAlkeneConfiguration.explicit_mass_known
