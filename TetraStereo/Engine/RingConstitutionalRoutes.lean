import TetraStereo.Engine.RingRoutePriorityBounds
import TetraStereo.Engine.RingAlkeneConfiguration
import TetraStereo.OneCenter.CIPAuthoritativeAromaticKekuleNormalization

/-! Route-uniform priorities through the represented-atom constitutional rules. -/
namespace TetraStereo.Engine.RingConstitutionalRoutes
open OneCenter RawMolecule RingRoutePriorityBounds RingEndocyclicClosure
open RingCorePrefix (tip)
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open AuthoritativeCIPMancudeTotality (LocalizedMancudeKekuleAdmissible)
open AuthoritativeCIPAromaticKekuleNormalization (localizedMancudeKekuleAdmissible?)
open private raw_tip from TetraStereo.Engine.RingCorePrefix

/-- The first strict constitutional rule, or an exact tie after Rule 2. -/
inductive Decision where
  | strict (stage : CanonicalRuleStage) (first : Bool)
  | tied
  deriving Repr, DecidableEq

def Decision.order : Decision → Ordering
  | .strict _ true => .gt
  | .strict _ false => .lt
  | .tied => .eq

def explain (x y : CanonicalBranchKey) : Decision :=
  match rule1a x y with
  | .gt => .strict .rule1a true
  | .lt => .strict .rule1a false
  | .eq =>
    match compareSparseCanonicalLayers compareRule1bRootDistance x.rule1b y.rule1b with
    | .gt => .strict .rule1b true
    | .lt => .strict .rule1b false
    | .eq =>
      match compareSparseCanonicalLayers compare x.rule2 y.rule2 with
      | .gt => .strict .rule2 true
      | .lt => .strict .rule2 false
      | .eq => .tied

theorem explain_order (x y : CanonicalBranchKey) : (explain x y).order = compareCanonicalBranchKeys x y := by
  change _ = (rule1a x y).then ((compareSparseCanonicalLayers compareRule1bRootDistance x.rule1b y.rule1b).then
    (compareSparseCanonicalLayers compare x.rule2 y.rule2))
  cases ha : rule1a x y <;> simp only [explain,ha,Decision.order,Ordering.then]
  cases compareSparseCanonicalLayers compareRule1bRootDistance x.rule1b y.rule1b <;> try rfl
  cases compareSparseCanonicalLayers compare x.rule2 y.rule2 <;> rfl

def decision? (m : RawMolecule) (past : List Nat) (p a c : Nat) : Option Decision := do
  let x ← armKey? m (past ++ [p]) a
  let y ← armKey? m (past ++ [p]) c
  return explain x y

/-- Both entry modes terminate at the ligand itself. This also covers
the singleton-core oxido bond-order convention. -/
private def leaf (m : RawMolecule) (p v : Nat) : Bool :=
  (m.canonicalChildCopies (tip v p [])).isEmpty && (m.canonicalChildCopies (tip v p [p])).isEmpty

private theorem terminal {m p v} (stop : leaf m p v = true) (past : List Nat) :
    m.canonicalTerminal (tip v p past) = true := by
  obtain ⟨fresh,entered⟩ := Bool.and_eq_true_iff.mp stop
  have copies : m.canonicalChildCopies (tip v p past) = [] := by
    cases past with
    | nil => exact List.isEmpty_iff.mp fresh
    | cons h t => exact List.isEmpty_iff.mp entered
  simp [canonicalTerminal,canonicalChildren,copies,tip,CanonicalBranchNode.forcedLeaf] at *

private theorem leaf_columns {m p v} (stop : leaf m p v = true) (past : List Nat)
    {x : CanonicalBranchKey} (ok : armKey? m (past ++ [p]) v = some x) :
    x.rule1a = [[([],⟨m.atomZAt v,1⟩)]] ∧ x.rule1b = [[([],(tip v p past.reverse).depth)]] ∧
    x.rule2 = [[([],m.atomMassAt v)]] := by
  have built := (raw_tip past ok).1
  rw [buildCanonicalBranchKeyAuthoritativeWithRule1b,if_pos (terminal stop _)] at built
  simp [canonicalRootKeyAuthoritativeWithRule1b?,canonicalRule1aLabelAuthoritative?,
    representedRule1bObservation,tip] at built
  cases built
  exact ⟨rfl,rfl,rfl⟩

/-- A heavier terminal isotope wins at every possible core depth. The
absolute Rule 1b distances change together and remain tied. -/
def terminalMassWins (m : RawMolecule) (p a c : Nat) : Bool :=
  leaf m p a && leaf m p c && m.atomZAt a == m.atomZAt c && m.atomMassAt c < m.atomMassAt a

theorem terminal_mass_decision {m p a c} (win : terminalMassWins m p a c = true) (past : List Nat)
    {x y} (hx : armKey? m (past ++ [p]) a = some x) (hy : armKey? m (past ++ [p]) c = some y) :
    explain x y = .strict .rule2 true := by
  simp only [terminalMassWins,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at win
  obtain ⟨⟨⟨la,lc⟩,z⟩,mass⟩ := win
  obtain ⟨ax,bx,cx⟩ := leaf_columns la past hx
  obtain ⟨ay,by',cy⟩ := leaf_columns lc past hy
  simp [explain,rule1a,ax,ay,bx,by',cx,cy,z,tip,CanonicalBranchNode.depth,
    compareSparseCanonicalLayers,compareSparseCanonicalLayer,compareSparseCanonicalEntry,
    compareLex,Ordering.byKey,List.compareLex_cons_cons,compareRule1bRootDistance,flip,
    compareCanonicalPath,Nat.compare_eq_gt.mpr mass,List.compareLex_nil_nil]

private def passes (m : RawMolecule) (p a c : Nat) (past : List Nat) : Bool :=
  ((decision? m past p a c).map Decision.order) == some .gt

private def skip (m : RawMolecule) (allowed : List Nat) (p a c probe : Nat) (past : List Nat) : Bool :=
  terminalMassWins m p a c || dominates m ⟨past,allowed⟩ (min probe (m.atomCount+1)) p a c

/-- A prescribed suffix of the ancestry can be fixed in advance. Earlier
atoms are prepended in physical traversal order. -/
def failure? (m : RawMolecule) (allowed base : List Nat) (p a c probe : Nat) : Option (List Nat) :=
  findFailingRoute m allowed p a c (skip m allowed p a c probe) (fun past => passes m p a c past = true) base

private structure Domain (m : RawMolecule) (allowed base : List Nat) (p a c : Nat) : Prop where
  admit : m.Admissible
  valence : m.ValenceOK
  matching : LocalizedMancudeKekuleAdmissible m
  bounds : ∀ v ∈ p::a::c::allowed, v < m.atomCount
  edges : 0 < m.bondOrder p a ∧ 0 < m.bondOrder p c
  different : p ≠ a ∧ p ≠ c
  legal : IsRoute m allowed p a c base

private theorem search_result {m allowed base p a c probe} (domain : Domain m allowed base p a c) :
    match failure? m allowed base p a c probe with
    | some past => IsRoute m allowed p a c past ∧ base <:+ past ∧
      ∃ x y, armKey? m (past ++ [p]) a = some x ∧ armKey? m (past ++ [p]) c = some y ∧
        compareCanonicalBranchKeys x y ≠ .gt
    | none => ∀ past, IsRoute m allowed p a c past → base <:+ past →
      ∃ x y, armKey? m (past ++ [p]) a = some x ∧ armKey? m (past ++ [p]) c = some y ∧
        compareCanonicalBranchKeys x y = .gt := by
  have keys := route_keys domain.admit domain.valence domain.matching domain.bounds domain.edges domain.different
  have pass_eq (past) {x y} (hx : armKey? m (past ++ [p]) a = some x)
      (hy : armKey? m (past ++ [p]) c = some y) :
      passes m p a c past = true ↔ compareCanonicalBranchKeys x y = .gt := by
    simp [passes,decision?,hx,hy,explain_order]
  have shortcut (past dest) (cert : skip m allowed p a c probe past = true)
      (route : IsRoute m allowed p a c dest) (inc : past ⊆ dest) : passes m p a c dest = true := by
    obtain ⟨x,hx⟩ := keys dest route a (.inl rfl)
    obtain ⟨y,hy⟩ := keys dest route c (.inr rfl)
    apply (pass_eq dest hx hy).mpr
    rw [← explain_order]
    rcases Bool.or_eq_true_iff.mp cert with mass | gap
    · rw [terminal_mass_decision mass dest hx hy]; rfl
    · have top := dominates_sound gap dest ⟨inc,route.1⟩ (min_le_right ..) hx hy
      simp [explain,top,Decision.order]
  have result := findFailingRoute_spec _ _ shortcut base domain.legal
  rw [← failure?] at result
  cases got : failure? m allowed base p a c probe with
  | none =>
    rw [got] at result
    intro past route suffix
    obtain ⟨x,hx⟩ := keys past route a (.inl rfl)
    obtain ⟨y,hy⟩ := keys past route c (.inr rfl)
    exact ⟨x,y,hx,hy,(pass_eq past hx hy).mp (result past route suffix)⟩
  | some past =>
    rw [got] at result
    obtain ⟨x,hx⟩ := keys past result.1 a (.inl rfl)
    obtain ⟨y,hy⟩ := keys past result.1 c (.inr rfl)
    exact ⟨result.1,result.2.1,x,y,hx,hy,fun h => result.2.2 ((pass_eq past hx hy).mpr h)⟩

/-- Exact uniform constitutional priority over every extension of the
prescribed route. A failure may be a later-rule reversal or a full tie. -/
theorem uniform_iff {m : RawMolecule} (allowed base : List Nat) (p a c probe : Nat)
    (admit : m.Admissible) (valence : m.ValenceOK) (matching : LocalizedMancudeKekuleAdmissible m)
    (bounds : ∀ v ∈ p::a::c::allowed, v < m.atomCount)
    (edges : 0 < m.bondOrder p a ∧ 0 < m.bondOrder p c) (different : p ≠ a ∧ p ≠ c)
    (legal : IsRoute m allowed p a c base) :
    failure? m allowed base p a c probe = none ↔ ∀ past, IsRoute m allowed p a c past → base <:+ past →
      ∃ x y, armKey? m (past ++ [p]) a = some x ∧ armKey? m (past ++ [p]) c = some y ∧
        compareCanonicalBranchKeys x y = .gt := by
  have result := search_result (probe := probe) ⟨admit,valence,matching,bounds,edges,different,legal⟩
  cases got : failure? m allowed base p a c probe with
  | none => rw [got] at result; exact iff_of_true rfl result
  | some past =>
    rw [got] at result
    obtain ⟨route,suffix,x,y,hx,hy,no⟩ := result
    apply iff_of_false (by simp)
    intro yes
    obtain ⟨u,v,hu,hv,strict⟩ := yes past route suffix
    rw [hx] at hu; rw [hy] at hv
    cases hu; cases hv; exact no strict

private instance {m allowed p a c base} : Decidable (IsRoute m allowed p a c base) := by
  unfold IsRoute; infer_instance

/-- Check the graph-domain hypotheses needed to supply complete keys at every
route. Natural and explicit masses must also be known for a chemical Rule 2 reading. -/
def querySupported (m : RawMolecule) (allowed base : List Nat) (p a c : Nat) : Bool :=
  m.admissible? && m.valenceOK? && localizedMancudeKekuleAdmissible? m &&
    m.atoms.all (fun atom => (rule2MassPico? atom.element atom.isotope?).isSome) &&
    (p::a::c::allowed).all (· < m.atomCount) && 0 < m.bondOrder p a && 0 < m.bondOrder p c &&
    p != a && p != c && a != c && decide (IsRoute m allowed p a c base)

private theorem ready_domain {m allowed base p a c} (ok : querySupported m allowed base p a c = true) :
    Domain m allowed base p a c := by
  simp only [querySupported,Bool.and_eq_true,admissible?_eq_true_iff,valenceOK?_eq_true_iff,
    AuthoritativeCIPAromaticKekuleNormalization.localizedMancudeKekuleAdmissible?_eq_true_iff,
    List.all_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨admit,valence⟩,matching⟩,_⟩,bounds⟩,ea⟩,ec⟩,da⟩,dc⟩,_⟩,legal⟩ := ok
  exact ⟨admit,valence,matching,bounds,⟨ea,ec⟩,⟨da,dc⟩,legal⟩

inductive Report where
  | uniform
  | counterexample (past : List Nat) (decision : Decision)
  deriving DecidableEq, Repr

/-- Missing input support is separate from a witnessed tie or reversal. -/
def report? (m : RawMolecule) (allowed base : List Nat) (p a c probe : Nat) : Option Report := do
  guard (querySupported m allowed base p a c)
  match failure? m allowed base p a c probe with
  | none => return .uniform
  | some past => return .counterexample past (← decision? m past p a c)

def Uniform (m : RawMolecule) (allowed base : List Nat) (p a c : Nat) : Prop :=
  ∀ past, IsRoute m allowed p a c past → base <:+ past →
    ∃ x y, armKey? m (past ++ [p]) a = some x ∧ armKey? m (past ++ [p]) c = some y ∧
      compareCanonicalBranchKeys x y = .gt

/-- Every public report refers to successful production keys. A returned
counterexample identifies the first deciding rule and its actual path. -/
theorem report_certificate {m allowed base p a c probe result} (got : report? m allowed base p a c probe = some result) :
    match result with
    | .uniform => Uniform m allowed base p a c
    | .counterexample past d => IsRoute m allowed p a c past ∧ base <:+ past ∧
      ∃ x y, armKey? m (past ++ [p]) a = some x ∧ armKey? m (past ++ [p]) c = some y ∧
        explain x y = d ∧ d.order = compareCanonicalBranchKeys x y ∧ d.order ≠ .gt := by
  cases ok : querySupported m allowed base p a c with
  | false => simp [report?,guard,ok] at got
  | true =>
    have spec := search_result (probe := probe) (ready_domain ok)
    cases hit : failure? m allowed base p a c probe with
    | none =>
      rw [hit] at spec
      simp [report?,guard,ok,hit] at got
      cases got; exact spec
    | some past =>
      rw [hit] at spec
      obtain ⟨legal,suffix,x,y,hx,hy,fail⟩ := spec
      simp [report?,guard,ok,hit,decision?,hx,hy] at got
      cases got
      exact ⟨legal,suffix,x,y,hx,hy,rfl,explain_order x y,fun h => fail ((explain_order x y).symm.trans h)⟩

/-- The checked interface always supplies either a uniformity certificate or
a physical counterexample for a supported query, even after a complete tie. -/
theorem report_available (m : RawMolecule) (allowed base : List Nat) (p a c probe : Nat) :
    (report? m allowed base p a c probe).isSome = querySupported m allowed base p a c := by
  cases ok : querySupported m allowed base p a c with
  | false => simp [report?,guard,ok]
  | true =>
    have spec := search_result (probe := probe) (ready_domain ok)
    cases hit : failure? m allowed base p a c probe with
    | none => simp [report?,guard,ok,hit]
    | some past =>
      rw [hit] at spec
      obtain ⟨_,_,x,y,hx,hy,_⟩ := spec
      simp [report?,guard,ok,hit,decision?,hx,hy]

/-- Exact criterion at the public entry point. Probe depth does not occur
on the right and cannot affect whether the ligand wins uniformly. -/
theorem report_uniform_iff (m : RawMolecule) (allowed base : List Nat) (p a c probe : Nat) :
    report? m allowed base p a c probe = some .uniform ↔
      querySupported m allowed base p a c = true ∧ Uniform m allowed base p a c := by
  cases ok : querySupported m allowed base p a c with
  | false => simp [report?,guard,ok]
  | true =>
    have domain := ready_domain ok
    have iff := uniform_iff allowed base p a c probe domain.admit domain.valence domain.matching
      domain.bounds domain.edges domain.different domain.legal
    change failure? m allowed base p a c probe = none ↔ Uniform m allowed base p a c at iff
    constructor
    · intro got
      exact ⟨rfl,report_certificate got⟩
    · rintro ⟨_,win⟩
      simp [report?,guard,ok,iff.mpr win]

private def priorityPair? (m : RawMolecule) (allowed : List Nat) (p q probe : Nat) : Option (Nat × Nat) :=
  match (m.writtenNeighbors p).erase q with
  | [a,c] =>
    if report? m allowed [] p a c probe == some .uniform then some (a,c)
    else if report? m allowed [] p c a probe == some .uniform then some (c,a)
    else none
  | _ => none

private theorem pair_uniform {m allowed p q probe a c} (got : priorityPair? m allowed p q probe = some (a,c)) :
    Uniform m allowed [] p a c := by
  unfold priorityPair? at got
  split at got
  · split at got
    · rename_i yes
      cases got
      exact report_certificate (beq_iff_eq.mp yes)
    · split at got
      · rename_i yes
        cases got
        exact report_certificate (beq_iff_eq.mp yes)
      · contradiction
  · contradiction



/-- E/Z for a specified C=C and a permitted set of earlier core atoms.
All physical priorities must hold throughout the corresponding path families.
This reports geometric configuration; ring-size naming omission is separate. -/
def configuration? (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) (allowed : List Nat) (probe : Nat) :
    Option AlkeneEZ := do
  let p := min i j
  let q := max i j
  guard (RingAlkeneConfiguration.supportedWithIsotopes m && g.positions.length == m.atomCount && m.bondOrder p q == 2)
  let (a,c) ← priorityPair? m allowed p q probe
  let (x,y) ← priorityPair? m allowed q p probe
  let cis ← RingMonoalkeneReport.Exocyclic.cisArm? (fun v => g.positions[v]?) p q a c x y
  return if cis then .Z else .E

theorem configuration_certificate {m : RawMolecule} {g : SpatialConfiguration} {i j allowed probe d}
    (got : configuration? m g i j allowed probe = some d) :
    let p := min i j
    let q := max i j
    m.bondOrder p q = 2 ∧ ∃ a c x y, Uniform m allowed [] p a c ∧ Uniform m allowed [] q x y ∧
      RingMonoalkeneReport.Exocyclic.cisArm? (fun v => g.positions[v]?) p q a c x y = some (d == .Z) := by
  let p := min i j
  let q := max i j
  cases ok : (RingAlkeneConfiguration.supportedWithIsotopes m && g.positions.length == m.atomCount && m.bondOrder p q == 2) with
  | false => simp_all [configuration?,p,q,guard]
  | true =>
    have edge : m.bondOrder p q = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
    cases hl : priorityPair? m allowed p q probe with
    | none => simp_all [configuration?,p,q,guard]
    | some left =>
      obtain ⟨a,c⟩ := left
      cases hr : priorityPair? m allowed q p probe with
      | none => simp_all [configuration?,p,q,guard]
      | some right =>
        obtain ⟨x,y⟩ := right
        refine ⟨edge,a,c,x,y,pair_uniform hl,pair_uniform hr,?_⟩
        cases hg : RingMonoalkeneReport.Exocyclic.cisArm? (fun v => g.positions[v]?) p q a c x y with
        | none => simp_all [configuration?,p,q,guard]
        | some b => cases b <;> cases d <;> simp_all [configuration?,p,q,guard]

/-- Naming report for the repository's isolated monocyclic axis, preserving
its existing small-ring omission. Larger rings require uniform priorities
for all earlier core atoms in the graph. -/
def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (probe : Nat) : Option RingEndocyclicReport.Reading := do
  guard (RingAlkeneConfiguration.supportedWithIsotopes m && g.positions.length == m.atomCount)
  let axis ← RingEndocyclicReport.axis? m
  match ← BlueBookP93.Cyclic.MonocyclicDoubleBondPolicy axis.path.length 1 with
  | .permanentlyOmit => return .omitted
  | .requireEZ => return .assigned (← configuration? m g axis.p axis.q (List.range m.atomCount) probe)

end TetraStereo.Engine.RingConstitutionalRoutes
assert_kernel_only TetraStereo.Engine.RingConstitutionalRoutes.uniform_iff
assert_kernel_only TetraStereo.Engine.RingConstitutionalRoutes.terminal_mass_decision
assert_kernel_only TetraStereo.Engine.RingConstitutionalRoutes.report_certificate
assert_kernel_only TetraStereo.Engine.RingConstitutionalRoutes.configuration_certificate
assert_kernel_only TetraStereo.Engine.RingConstitutionalRoutes.report_available
assert_kernel_only TetraStereo.Engine.RingConstitutionalRoutes.report_uniform_iff
