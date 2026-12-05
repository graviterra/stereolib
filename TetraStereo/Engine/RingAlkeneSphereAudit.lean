import TetraStereo.Engine.RingAlkeneAuxiliary
import TetraStereo.Engine.RingCompleteAtomicRows

/-! Record the first unequal addressed Rule 1a sphere for each rooted
comparison used by the ring alkene configuration reader. Tables retain the rational
atomic labels of multiple-bond duplicates in delocalized systems. -/
namespace TetraStereo.Engine.RingAlkeneSphereAudit
open OneCenter RawMolecule RingRationalLigand RingEndocyclicClosure RingAlkeneConfiguration
open BlueBookP93.Cyclic (DoubleBondDescriptorPolicy MonocyclicDoubleBondPolicy)
open LocalizedGenericMarkedRecalculation (Geometry)
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)

inductive Decision where
  | tied
  | first (earlier : Nat) (leftWins : Bool)
  deriving DecidableEq, Repr

def Decision.sign : Decision → Ordering
  | .tied => .eq
  | .first _ left => if left then .gt else .lt

def Decision.through : Decision → Nat → Ordering
  | .tied,_ => .eq
  | .first k left,n => if k < n then (if left then .gt else .lt) else .eq

/-- The first unequal sphere, counted from the attachment atom in sphere I. -/
def Decision.sphere? : Decision → Option Nat
  | .tied => none
  | .first k _ => some (k+1)

private def later : Decision → Decision
  | .tied => .tied
  | .first k b => .first (k+1) b

def scan : Table → Table → Decision
  | [],[] => .tied
  | [],_::_ => .first 0 false
  | _::_,[] => .first 0 true
  | a::as,b::bs =>
    match compareSparseCanonicalLayer compareRule1aValue a b with
    | .lt => .first 0 false
    | .gt => .first 0 true
    | .eq => later (scan as bs)

private theorem later_prefix (d : Decision) (n : Nat) : (later d).through (n+1) = d.through n := by
  cases d <;> simp [later,Decision.through]

private theorem empty_prefix (d : Decision) : d.through 0 = .eq := by cases d <;> simp [Decision.through]

/-- The one returned sphere determines every shorter and longer reading. -/
theorem prefixes (a b : Table) (n : Nat) :
    compareTable (a.take n) (b.take n) = (scan a b).through n := by
  induction a generalizing b n with
  | nil => cases b <;> cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => exact (empty_prefix _).symm
    | succ n =>
      cases b with
      | nil => rfl
      | cons y ys =>
        simp only [List.take_succ_cons,compareTable,compareSparseCanonicalLayers,List.compareLex_cons_cons,scan]
        cases h : compareSparseCanonicalLayer compareRule1aValue x y with
        | eq => exact (ih ys n).trans (later_prefix _ _).symm
        | lt | gt => rfl

theorem full (a b : Table) : compareTable a b = (scan a b).sign := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [compareTable,compareSparseCanonicalLayers,List.compareLex_cons_cons,scan]
      cases h : compareSparseCanonicalLayer compareRule1aValue x y with
      | eq =>
        have same (s : Decision) : (later s).sign = s.sign := by cases s <;> rfl
        exact (ih ys).trans (same _).symm
      | lt | gt => rfl

def arm? (m : RawMolecule) (history : List Nat) (ligand : Nat) : Option Table := do
  let n ← RingChemicalPriority.occurrence? m (history ++ [ligand])
  RingCompleteAtomicRows.rows? m representedRule1bObservation (m.atomCount+1) n

def raw? (m : RawMolecule) (h : List Nat) (a b : Nat) : Option Decision := do
  return scan (← arm? m h a) (← arm? m h b)

def strict? : Decision → Option Bool
  | .first _ left => some left
  | .tied => none

structure EndTrace where
  a : Nat
  b : Nat
  fresh : Option Decision
  entered : Option Decision
  deriving Repr

def endTrace? (m : RawMolecule) (p q : Nat) : Option EndTrace :=
  match (m.writtenNeighbors p).erase q with
  | [a,b] => some ⟨a,b,raw? m [p] a b,raw? m [q,p] a b⟩
  | _ => none

def EndTrace.order? (s : EndTrace) : Option EndOrder := do
  return ⟨s.a,s.b,← s.fresh.bind strict?,← s.entered.bind strict?⟩

structure Audit where
  frame : RingAlkeneConfiguration.Frame
  policy : DoubleBondDescriptorPolicy
  leftEnd : Option EndTrace
  rightEnd : Option EndTrace
  noPiLeft : Option Decision
  noPiRight : Option Decision
  deriving Repr

def Audit.rankings? (s : Audit) : Option Ranks := do
  let l ← s.leftEnd.bind EndTrace.order?
  let r ← s.rightEnd.bind EndTrace.order?
  return ⟨l.pick l.fresh == s.frame.leftRing,l.pick l.entered == s.frame.leftRing,
    r.pick r.fresh == s.frame.rightRing,r.pick r.entered == s.frame.rightRing⟩

def Audit.report (s : Audit) (g : Geometry) (p q : Nat) : Report :=
  let cis := s.frame.cis? g p q
  ⟨s.frame,s.policy,cis.map (fun c => if c then .cis else .trans),
   cis.bind (fun c => s.rankings?.map (fun r => r.readings c)),do
     let c ← cis
     return descriptor c (← s.noPiLeft.bind strict?) (← s.noPiRight.bind strict?)⟩

def make (m : RawMolecule) (p q : Nat) (f : RingAlkeneConfiguration.Frame) (policy : DoubleBondDescriptorPolicy) : Audit :=
  let reduced := withoutAxisPi m p q
  ⟨f,policy,endTrace? m p q,endTrace? m q p,raw? reduced [p] f.leftRing f.leftOther,
    raw? reduced [q] f.rightRing f.rightOther⟩

/-- The only inputs are a raw hydrogen-complete graph and the two axis atom
IDs. Domain, frame and naming policy are checked before measuring a face. -/
def audit? (m : RawMolecule) (i j : Nat) : Option Audit := do
  let p := min i j
  let q := max i j
  guard (supported m)
  let f ← frame? m p q
  let policy ← MonocyclicDoubleBondPolicy f.val.path.length (f.val.doubleCount m)
  return make m p q f.val policy

/-- Reconstruct the existing report using only the audited graph observations. -/
def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option Report := do
  guard (g.positions.length == m.atomCount)
  let a ← audit? m i j
  return a.report (fun z => g.positions[z]?) (min i j) (max i j)

end TetraStereo.Engine.RingAlkeneSphereAudit
