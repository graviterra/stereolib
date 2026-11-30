import TetraStereo.Engine.RingEndocyclicReport
import TetraStereo.Engine.RingEndocyclicCoreCut

/-! Full Rule 1a comparisons at the two ends of a monocyclic C=C. The two
possible root histories are retained whenever they affect the reading. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingEndocyclicClosure
open OneCenter RingMonoalkeneReport RingEndocyclicReport
open LocalizedGenericMarkedRecalculation (Geometry mirror)
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open RawMolecule (CanonicalBranchKey)

/-- Compare the outward subgraph at the physical ligand after the given
history. With the partner first, a subsequent return to it is a duplicate. -/
def armKey? (m : RawMolecule) (history : List Nat) (ligand : Nat) : Option CanonicalBranchKey := do
  let n ← RingChemicalPriority.occurrence? m (history ++ [ligand])
  let k ← m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation
    (m.atomCount + 1) n
  guard k.complete
  return k

private def advance (m : RawMolecule) (n : RawMolecule.CanonicalBranchNode) (a : Nat) :=
  (m.canonicalChildren n).find? fun child => child.atom == a && !child.forcedLeaf

private theorem advance_shape {m : RawMolecule} {n v : RawMolecule.CanonicalBranchNode} {a : Nat}
    (ok : advance m n a = some v) : v = ⟨a,n.atom,a::n.history,.realAtom⟩ := by
  have sel := List.find?_some (p := fun c : RawMolecule.CanonicalBranchNode =>
    c.atom == a && !c.forcedLeaf) ok
  have hit : v.atom = a := eq_of_beq (Bool.and_eq_true_iff.mp sel).1
  have real : v.forcedLeaf = false := by simpa using (Bool.and_eq_true_iff.mp sel).2
  have mem := List.mem_of_find?_eq_some (show (m.canonicalChildren n).find? _ = some v from ok)
  have hist := m.canonicalChildren_history n v mem
  have parent := m.canonicalChildren_parent_eq n v mem
  cases v with
  | mk id prev path tag =>
    cases tag <;> simp_all [RawMolecule.CanonicalBranchNode.forcedLeaf]

private theorem reached_one {m : RawMolecule} {p a : Nat} {v : RawMolecule.CanonicalBranchNode}
    (ok : RingChemicalPriority.occurrence? m [p,a] = some v) : v = RawMolecule.canonicalRoot p a := by
  by_cases bound : p < m.atomCount
  · apply advance_shape (n := canonicalCenterRoot p)
    simpa [RingChemicalPriority.occurrence?,advance,guard,bound,List.foldlM_cons] using ok
  · simp [RingChemicalPriority.occurrence?,guard,bound] at ok

private theorem reached_two {m : RawMolecule} {q p a : Nat} {v : RawMolecule.CanonicalBranchNode}
    (ok : RingChemicalPriority.occurrence? m [q,p,a] = some v) : v = ⟨a,p,[a,p,q],.realAtom⟩ := by
  by_cases bound : q < m.atomCount
  · have walk : ((advance m (canonicalCenterRoot q) p).bind fun u => advance m u a) = some v := by
      simpa [RingChemicalPriority.occurrence?,advance,guard,bound,List.foldlM_cons] using ok
    obtain ⟨mid,hm,tail⟩ := Option.bind_eq_some_iff.mp walk
    rw [advance_shape hm] at tail
    exact advance_shape tail
  · simp [RingChemicalPriority.occurrence?,guard,bound] at ok

/-- On every admitted input the exact occurrences used to compile the two
complete Rule 1a keys have the partner-cut relationship at every depth.
The equality retains atom IDs and branching, independently of duplicate distances. -/
theorem molecular_partner_cut {m : RawMolecule} {p q a : Nat} (ok : supported m = true)
    (exterior : a ≠ q) {fresh entered : RawMolecule.CanonicalBranchNode}
    (hf : RingChemicalPriority.occurrence? m [p,a] = some fresh)
    (he : RingChemicalPriority.occurrence? m [q,p,a] = some entered) (fuel : Nat) :
    RingEndocyclicCoreCut.tree m (fun _ => false) fuel entered =
      RingEndocyclicCoreCut.tree m (· == q) fuel fresh := by
  have ordinary : RingEndocyclicCoreCut.OrdinaryOrders m := by
    apply RingEndocyclicCoreCut.ordinary_of_no_oxygen
    intro atom member oxygen
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp member
    have present : (atom,i) ∈ m.atoms.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hi)
    have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (atom,i) present
    simp [oxygen] at good
  rw [reached_one hf,reached_two he]
  exact RingEndocyclicCoreCut.exterior_cut m ordinary p q a fuel exterior

def rule1a (a b : CanonicalBranchKey) :=
  RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel a.rule1a b.rule1a

def Senior (m : RawMolecule) (history : List Nat) (a b : Nat) : Prop :=
  ∃ x y, armKey? m history a = some x ∧ armKey? m history b = some y ∧ rule1a x y = .gt

private def senior? (m : RawMolecule) (h : List Nat) (a b : Nat) :
    Option {first : Bool // if first then Senior m h a b else Senior m h b a} := do
  let ⟨x,hx⟩ ← (armKey? m h a).attach
  let ⟨y,hy⟩ ← (armKey? m h b).attach
  if gt : rule1a x y = .gt then return ⟨true,x,y,hx,hy,gt⟩
  if gt : rule1a y x = .gt then return ⟨false,y,x,hy,hx,gt⟩
  none

structure EndOrder where
  a : Nat
  b : Nat
  fresh : Bool
  entered : Bool
  deriving Repr, DecidableEq

def EndOrder.Valid (o : EndOrder) (m : RawMolecule) (p q : Nat) : Prop :=
  [o.a,o.b] = (m.writtenNeighbors p).erase q ∧
  (if o.fresh then Senior m [p] o.a o.b else Senior m [p] o.b o.a) ∧
  (if o.entered then Senior m [q,p] o.a o.b else Senior m [q,p] o.b o.a)

def order? (m : RawMolecule) (p q : Nat) : Option {o : EndOrder // o.Valid m p q} := do
  let ns := (m.writtenNeighbors p).erase q
  match eq : ns with
  | [a,b] =>
    let ⟨f,hf⟩ ← senior? m [p] a b
    let ⟨e,he⟩ ← senior? m [q,p] a b
    return ⟨⟨a,b,f,e⟩,eq.symm,hf,he⟩
  | _ => none

/-- Choose the senior ligand on each end in a fixed physical coordinate frame. -/
def descriptor (cis leftFirst rightFirst : Bool) : AlkeneEZ :=
  if cis == (leftFirst == rightFirst) then .Z else .E

/-- If a symmetry transports the first ligand to the first (aligned) or to
the second (unaligned), every transported strict choice yields the same E/Z. -/
theorem transported_choice (cis aligned choice : Bool) :
    descriptor cis choice (choice == aligned) = descriptor cis true aligned := by
  cases cis <;> cases aligned <;> cases choice <;> rfl

/-- Root orientation exchanges only the two mixed constructions. -/
theorem exchange_ends (cis a b : Bool) : descriptor cis a b = descriptor cis b a := by
  cases cis <;> cases a <;> cases b <;> rfl

/-- The algebraic reading equals the four-coordinate-pair test in the
selected physical order, including on degenerate geometries. -/
theorem geometry_selection (g : Geometry) (p q a b x y : Nat) (l r : Bool) :
    (Exocyclic.cisArm? g p q (if l then a else b) (if l then b else a)
        (if r then x else y) (if r then y else x)).map (fun c => descriptor c true true) =
      (Exocyclic.cisArm? g p q a b x y).map (fun c => descriptor c l r) := by
  cases l <;> cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first
    | rfl
    | rw [Exocyclic.cis_rows,Exocyclic.cis_exchange]
      cases Exocyclic.cisArm? g p q a b x y with
      | none => rfl
      | some c => cases c <;> rfl
    | rw [Exocyclic.cis_rows]
      cases Exocyclic.cisArm? g p q a b x y with
      | none => rfl
      | some c => cases c <;> rfl
    | rw [Exocyclic.cis_exchange]
      cases Exocyclic.cisArm? g p q a b x y with
      | none => rfl
      | some c => cases c <;> rfl

/-- The children of the real opposite endpoint are two C copies and one H,
whereas the entered construction ends at a terminal duplicate. For k
methylene rows on the ring and t+1 carbons in the straight pendant chain,
these are the exact comparisons for arbitrarily long profiles. -/
theorem straight_profiles (t k : Nat) :
    compare (Exocyclic.chainProfile t [1,1,1]) (Exocyclic.chainProfile k [6,6,1]) = .lt ∧
    compare (Exocyclic.chainProfile t [1,1,1]) (Exocyclic.chainProfile k [0,0,0]) =
      (if k < t+1 then .gt else .lt) := by
  refine ⟨?_,Exocyclic.chain_priority t k⟩
  induction t generalizing k with
  | zero => cases k <;> rfl
  | succ t ih => cases k with
    | zero => rfl
    | succ k => exact ih k

/-- Produce a candidate correspondence by sorting the single-bond trees
rooted at either end. The other alkene end is distinguished in the code.
The independent graph check below validates the resulting permutation. -/
private def tree? (m : RawMolecule) (mark : Nat) :
    Nat → Nat → Nat → Option (List Nat × List Nat)
  | 0, _, _ => none
  | fuel+1, parent, v => do
    let atom ← m.atoms[v]?
    let ns := (m.writtenNeighbors v).filter fun w => w != parent && m.bondOrder v w == 1
    let children ← ns.mapM (tree? m mark fuel v)
    let children := children.mergeSort fun x y => decide (x.1 ≤ y.1)
    return (atom.element.atomicNumber :: (if v == mark then 1 else 0) :: ns.length ::
      children.flatMap Prod.fst, v :: children.flatMap Prod.snd)

def exchangeMap? (m : RawMolecule) (p q : Nat) : Option (List Nat) := do
  let x ← tree? m q (m.atomCount+1) p p
  let y ← tree? m p (m.atomCount+1) q q
  guard (x.1 == y.1)
  let pairs := x.2.zip y.2
  (List.range m.atomCount).mapM fun i => pairs.lookup i

/-- A permutation of all written atoms, preserving elements and every bond
order, which interchanges the focus atoms. The public domain additionally
requires zero charge and no isotope labels throughout. -/
def IsExchange (m : RawMolecule) (p q : Nat) (image : List Nat) : Prop :=
  image.Perm (List.range m.atomCount) ∧ image[p]? = some q ∧ image[q]? = some p ∧
  ((List.range m.atomCount).all fun i =>
    (m.atoms[i]?).map (·.element) == (image[i]? >>= fun j => m.atoms[j]?).map (·.element)) = true ∧
  (m.bonds.all fun edge =>
    match image[edge.source]?, image[edge.target]? with
    | some a, some b => m.bondOrder a b == m.bondOrder edge.source edge.target
    | _,_ => false) = true
instance (m : RawMolecule) (p q : Nat) (image : List Nat) : Decidable (IsExchange m p q image) := by
  unfold IsExchange
  infer_instance

def Alignment (image : List Nat) (l r : EndOrder) (aligned : Bool) : Prop :=
  image[l.a]? = some (if aligned then r.a else r.b) ∧
  image[l.b]? = some (if aligned then r.b else r.a) ∧
  (l.fresh == aligned) = r.fresh ∧ (l.entered == aligned) = r.entered ∧ r.a ≠ r.b
instance (image : List Nat) (l r : EndOrder) (aligned : Bool) :
    Decidable (Alignment image l r aligned) := by unfold Alignment; infer_instance

def EndOrder.pick (o : EndOrder) (first : Bool) := if first then o.a else o.b

/-- Transport refers to the IDs of the chosen physical atoms. A checked
alignment equates that condition with the parity used by the geometry test. -/
theorem alignment_transport {image : List Nat} {l r : EndOrder} {aligned : Bool}
    (h : Alignment image l r aligned) (x y : Bool) :
    image[l.pick x]? = some (r.pick y) ↔ (x == aligned) = y := by
  obtain ⟨ha,hb,_,_,distinct⟩ := h
  cases x <;> cases y <;> cases aligned <;> simp_all [EndOrder.pick,Ne.symm distinct]

def alignment? (m : RawMolecule) (p q : Nat) (l r : EndOrder) :
    Option {aligned : Bool // ∃ image, IsExchange m p q image ∧ Alignment image l r aligned} := do
  let image ← exchangeMap? m p q
  if h : IsExchange m p q image then
    if ha : Alignment image l r true then return ⟨true,image,h,ha⟩
    if ha : Alignment image l r false then return ⟨false,image,h,ha⟩
  none

structure Alternatives where
  independent : AlkeneEZ
  bothEntered : AlkeneEZ
  firstRoot : AlkeneEZ
  secondRoot : AlkeneEZ
  deriving Repr, DecidableEq

inductive Reading where
  | omitted
  | invariant (d : AlkeneEZ)
  | byExchange (transported : AlkeneEZ) (alternatives : Alternatives)
  | sensitive (alternatives : Alternatives)
  deriving Repr, DecidableEq

def classify (m : RawMolecule) (p q : Nat) (l r : EndOrder) (cis : Bool) : Reading :=
  let choices := Alternatives.mk (descriptor cis l.fresh r.fresh) (descriptor cis l.entered r.entered)
    (descriptor cis l.fresh r.entered) (descriptor cis l.entered r.fresh)
  if l.fresh == l.entered && r.fresh == r.entered then .invariant choices.independent
  else if l.fresh != l.entered && r.fresh != r.entered then
    match alignment? m p q l r with
    | some aligned => .byExchange (descriptor cis true aligned.val) choices
    | none => .sensitive choices
  else .sensitive choices

/-- A strict ligand assignment that transports the physical atom IDs must
give the indicated descriptor. The single-root alternatives remain available
when only the descriptor, rather than the individual selections, is invariant. -/
theorem exchange_certificate {m : RawMolecule} {p q : Nat} {l r : EndOrder}
    {cis : Bool} {d : AlkeneEZ} {alternatives : Alternatives}
    (found : classify m p q l r cis = .byExchange d alternatives) :
    ∃ image aligned, IsExchange m p q image ∧ Alignment image l r aligned ∧
      ∀ x y, image[l.pick x]? = some (r.pick y) → descriptor cis x y = d := by
  unfold classify at found
  split at found
  · cases found
  split at found
  · cases h : alignment? m p q l r with
    | none => simp [h] at found
    | some witness =>
      simp only [h,Reading.byExchange.injEq] at found
      obtain ⟨image,automorphism,aligned⟩ := witness.property
      refine ⟨image,witness.val,automorphism,aligned,?_⟩
      intro x y physical
      rw [← (alignment_transport aligned x y).mp physical]
      exact (transported_choice ..).trans found.1
  · cases found

theorem invariant_certificate {m : RawMolecule} {p q : Nat} {l r : EndOrder}
    {cis : Bool} {d : AlkeneEZ} (found : classify m p q l r cis = .invariant d) (x y : Bool) :
    descriptor cis (if x then l.entered else l.fresh) (if y then r.entered else r.fresh) = d := by
  unfold classify at found
  split at found
  · rename_i h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [beq_iff_eq] at hl hr
    simpa [← hl,← hr] using Reading.invariant.inj found
  split at found
  · cases h : alignment? m p q l r <;> simp [h] at found
  · cases found

def readAxis? (m : RawMolecule) (g : Geometry) (axis : Axis) : Option Reading := do
  match ← BlueBookP93.Cyclic.MonocyclicDoubleBondPolicy axis.path.length 1 with
  | .permanentlyOmit => return .omitted
  | .requireEZ =>
    let l ← order? m axis.p axis.q
    let r ← order? m axis.q axis.p
    let cis ← Exocyclic.cisArm? g axis.p axis.q l.val.a l.val.b r.val.a r.val.b
    return classify m axis.p axis.q l.val r.val cis

def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) : Option Reading := do
  guard (supported m && g.positions.length == m.atomCount)
  readAxis? m (fun i => g.positions[i]?) (← axis? m)

/-- Trace a public non-omission to its actual cycle, four physical exterior
ligands, full-depth comparisons in both contexts, and measured coordinates. -/
theorem reading_certificate {m : RawMolecule} {g : SpatialConfiguration} {d : Reading}
    (found : fromRaw? m g = some d) (reported : d ≠ .omitted) :
    ∃ (axis : Axis) (l r : EndOrder) (cis : Bool), axis.Realizes m ∧ 8 ≤ axis.path.length ∧
      l.Valid m axis.p axis.q ∧ r.Valid m axis.q axis.p ∧
      Exocyclic.cisArm? (fun i => g.positions[i]?) axis.p axis.q l.a l.b r.a r.b = some cis ∧
      classify m axis.p axis.q l r cis = d := by
  unfold fromRaw? at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
  obtain ⟨_,_,axis,ha,read⟩ := found
  unfold readAxis? at read
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
  obtain ⟨policy,hp,read⟩ := read
  cases policy with
  | permanentlyOmit => cases read; exact (reported rfl).elim
  | requireEZ =>
    simp only [Option.bind_eq_some_iff] at read
    obtain ⟨l,_,r,_,cis,hc,out⟩ := read
    have size := (BlueBookP93.Cyclic.monocyclicDoubleBondPolicy_eq_requireEZ_iff _ _).mp hp
    exact ⟨axis,l.val,r.val,cis,axis_sound ha,by omega,l.property,r.property,hc,Option.some.inj out⟩

/-- A symmetry-constrained prediction retains a competing shared-root
reading. Only unconditional four-history agreement becomes an ordinary E/Z. -/
def Reading.toBond? : Reading → Option RingEndocyclicReport.Reading
  | .invariant d => some (.assigned d)
  | .omitted => some .omitted
  | .sensitive _ | .byExchange _ _ => none

/-- The ordinary API keeps its early priority path. When that path cannot
rank both ends, the full comparison can certify a further E/Z assignment. -/
def stableAxis? (m : RawMolecule) (g : Geometry) (axis : Axis) :
    Option RingEndocyclicReport.Reading := do
  match ← BlueBookP93.Cyclic.MonocyclicDoubleBondPolicy axis.path.length 1 with
  | .permanentlyOmit => return .omitted
  | .requireEZ =>
    let depth := axis.path.length - 2
    match RingEndocyclicReport.order? m axis.p axis.q depth,
        RingEndocyclicReport.order? m axis.q axis.p depth with
    | some (a,b),some (x,y) =>
      let cis ← Exocyclic.cisArm? g axis.p axis.q a b x y
      return .assigned (if cis then .Z else .E)
    | _,_ => (← readAxis? m g axis).toBond?

def stableFromRaw? (m : RawMolecule) (g : SpatialConfiguration) := do
  guard (supported m && g.positions.length == m.atomCount)
  stableAxis? m (fun i => g.positions[i]?) (← axis? m)

/-- Every successful earlier reading, including small-ring omission,
survives extension at identical coordinates. -/
theorem extends_early {m : RawMolecule} {g : SpatialConfiguration} {d : RingEndocyclicReport.Reading}
    (early : RingEndocyclicReport.fromRaw? m g = some d) : stableFromRaw? m g = some d := by
  unfold RingEndocyclicReport.fromRaw? at early
  unfold stableFromRaw?
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at early ⊢
  obtain ⟨u,hu,axis,ha,e⟩ := early
  refine ⟨u,hu,axis,ha,?_⟩
  unfold RingEndocyclicReport.readAxis? at e
  unfold stableAxis?
  cases hp : BlueBookP93.Cyclic.MonocyclicDoubleBondPolicy axis.path.length 1 with
  | none => simp [hp] at e
  | some policy =>
    cases policy with
    | permanentlyOmit => simpa [hp] using e
    | requireEZ =>
      cases hl : RingEndocyclicReport.order? m axis.p axis.q (axis.path.length-2) with
      | none => simp [hp,hl] at e
      | some l =>
        cases hr : RingEndocyclicReport.order? m axis.q axis.p (axis.path.length-2) with
        | none => simp [hp,hl,hr] at e
        | some r => simpa [hp,hl,hr] using e

theorem stable_reflection (m : RawMolecule) (g : SpatialConfiguration) :
    stableFromRaw? m ⟨g.positions.map CartesianPoint3.reflectX⟩ = stableFromRaw? m g := by
  let geom : Geometry := fun i => g.positions[i]?
  have coord : (fun i => (g.positions.map CartesianPoint3.reflectX)[i]?) = mirror geom := by
    funext i
    simp [geom,mirror]
  simp only [stableFromRaw?,List.length_map,coord,stableAxis?,readAxis?,Exocyclic.cis_mirror]
  rfl

theorem reflection (m : RawMolecule) (g : SpatialConfiguration) :
    fromRaw? m ⟨g.positions.map CartesianPoint3.reflectX⟩ = fromRaw? m g := by
  let geom : Geometry := fun i => g.positions[i]?
  have coord : (fun i => (g.positions.map CartesianPoint3.reflectX)[i]?) = mirror geom := by
    funext i
    simp [geom,mirror]
  simp only [fromRaw?,List.length_map,coord,readAxis?,Exocyclic.cis_mirror]
  rfl

end TetraStereo.Engine.RingEndocyclicClosure

assert_kernel_only TetraStereo.Engine.RingEndocyclicClosure.transported_choice
assert_kernel_only TetraStereo.Engine.RingEndocyclicClosure.straight_profiles
assert_kernel_only TetraStereo.Engine.RingEndocyclicClosure.reflection

assert_kernel_only TetraStereo.Engine.RingEndocyclicClosure.geometry_selection
assert_kernel_only TetraStereo.Engine.RingEndocyclicClosure.exchange_certificate
assert_kernel_only TetraStereo.Engine.RingEndocyclicClosure.reading_certificate
assert_kernel_only TetraStereo.Engine.RingEndocyclicClosure.extends_early
assert_kernel_only TetraStereo.Engine.RingEndocyclicClosure.stable_reflection
assert_kernel_only TetraStereo.Engine.RingEndocyclicClosure.invariant_certificate
assert_kernel_only TetraStereo.Engine.RingEndocyclicClosure.molecular_partner_cut
