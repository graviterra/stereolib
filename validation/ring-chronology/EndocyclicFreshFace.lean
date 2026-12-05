import EndocyclicFreshKeys

/-! Both fresh-endpoint choices on the same intact C=C and the descriptor
on each measured face. -/
namespace EndocyclicFreshFace
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open OccurrenceNuclearKey EndocyclicDoubleReturn OpeningPriorityCertificate RawRingClosure
open RingEndocyclicClosure
open private source forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private select from PartnerMethyleneWalk
open private project from TetraStereo.Engine.RingRationalLigand
open private strict_take from TetraStereo.Engine.RingCoreDistance
open private carbonZ from AlkylGraphPath
open private touches from PartnerHydrogenLeaves

private theorem neighbor {m : RawMolecule} {root a} (dom : Ordinary m) (inside : root < m.atomCount)
    (different : root ≠ a) (edge : Linked m root a) :
    ∃ k, armKey? m [root] a = some k ∧ (project k).take 1 = [[([],(m.atomZAt a : ℚ))]] := by
  obtain ⟨t,dst,built,walk,_,_⟩ := CappedDonorPaths.in_tree dom.admitted inside [a]
    (by simp [different]) (List.isChain_pair.mpr edge)
  obtain ⟨u,mem,atom,real,_⟩ := select walk
  obtain ⟨k,hit,rows⟩ := EndocyclicFreshKeys.real_arm dom inside built mem (by simp [CanonicalBranchNode.forcedLeaf,real])
  refine ⟨k,atom ▸ hit,?_⟩
  rw [rows,nuclear_prefix m (d := 0) (by omega)]
  cases u
  simp only [source] at atom
  simp only [forwardTree,nuclear,atom]
  rfl

/-- At an H-bearing endpoint any real carbon neighbour outranks its
hydrogen in the first sphere of the full authoritative keys. -/
private theorem carbon_hydrogen {m : RawMolecule} {q v h : Nat} (dom : Ordinary m) (inside : q < m.atomCount)
    (cv : q ≠ v) (ch : q ≠ h) (e : Linked m q v) (f : Linked m q h)
    (six : m.atomZAt v = 6) (one : m.atomZAt h = 1) : Senior m [q] v h := by
  obtain ⟨x,hx,xrow⟩ := neighbor dom inside cv e
  obtain ⟨y,hy,yrow⟩ := neighbor dom inside ch f
  refine ⟨x,y,hx,hy,?_⟩
  unfold rule1a
  rw [← compare_projection]
  have order : compareTable ((project x).take 1) ((project y).take 1) = .gt := by
    rw [xrow,yrow,six,one]; decide
  exact (strict_take _ 1 (project x) (project y) (by
    rw [show ((project x).take 1).compareLex _ ((project y).take 1) = .gt from order]; decide)).trans order

def otherRingNeighbor {m root} (r : Ring m root) := (r.first :: r.rest).getLast (by simp)
def partnerH {m root} (r : Ring m root) := ExpandedMethylene.hydrogen m r.partner 0

theorem other_end {m : RawMolecule} {root} (ad : m.Admissible) (dom : Ordinary m.withExplicitHydrogens)
    (r : Ring m root) : Senior m.withExplicitHydrogens [r.partner] (otherRingNeighbor r) (partnerH r) := by
  let sp := r.first :: r.rest
  let q := r.partner
  let v := (otherRingNeighbor r)
  let h := (partnerH r)
  let out := m.withExplicitHydrogens
  have look := r.carbons q (by simp [q])
  have old : q < m.atomCount := listGet?_eq_some_implies_lt _ _ _ look
  have inside : q < out.atomCount := by dsimp [out]; rw [RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum]; omega
  have booked : m.hydrogenCountAt q = 1 := by simp only [hydrogenCountAt,look,show m.incidentBondOrderSum q = 3 from r.partnerValence]; rfl
  have inventory := ExpandedMethylene.slot ad.1 (v := q) (j := 0) old (by omega)
  have hEdge : (⟨q,h,.single⟩ : RawBond) ∈ out.bonds := (List.mem_filter.mp (inventory ▸ List.mem_cons_self)).1
  have hIn : h < out.atomCount := (dom.admitted.1 _ hEdge).2.1
  have high : m.atomCount ≤ h := by dsimp [h,partnerH,ExpandedMethylene.hydrogen]; omega
  have atH := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le m h high hIn
  have one : out.atomZAt h = 1 := by simp [out,atomZAt,atH,AtomSpec.aliphatic,Element.atomicNumber]
  obtain ⟨xs,s,eq⟩ : ∃ xs s, sp = xs ++ [s] := by
    cases e : sp.reverse with
    | nil => have := List.reverse_eq_nil_iff.mp e; simp [sp] at this
    | cons s ys => exact ⟨ys.reverse,s,by simpa using congrArg List.reverse e⟩
  have last : v = s := by change sp.getLast _ = s; simp [eq]
  have route : (root :: sp ++ [q]).IsChain (Linked m) := r.edges
  rw [eq] at route
  have suffix : (xs ++ [s,q]).IsChain (Linked m) := by simpa [List.append_assoc] using route.tail
  have edge : Linked m s q := List.isChain_pair.mp (List.IsChain.right_of_append suffix)
  obtain ⟨bond,mem,joins⟩ := linked_comm edge
  have present := m.withExplicitHydrogens_oldBond_mem _ mem
  have distinct : s ≠ q := by
    have nd : (sp ++ [q]).Nodup := (List.nodup_cons.mp r.simple).2
    rw [eq,List.append_assoc] at nd
    exact (by simpa using (List.nodup_append.mp nd).2.1 : s ≠ q)
  have member : s ∈ sp ++ [q] := by simp [eq]
  apply carbon_hydrogen dom inside (v := v) (h := h) (by rw [last]; exact distinct.symm) (by omega)
  · exact last ▸ ⟨bond,present,joins⟩
  · exact ⟨_,hEdge,by simp [RawBond.connects]⟩
  · exact last ▸ carbonZ (r.carbons s member)
  · exact one

/-- Both selected ring continuations are senior in the independent
fresh-endpoint reading. The ring-cis face gives Z and the ring-trans face E. -/
theorem both_ends {m : RawMolecule} {root} (ad : m.Admissible) (dom : Ordinary m.withExplicitHydrogens)
    (r : Ring m root) (a : AlkylGraphPath.Arm m root) :
    Senior m.withExplicitHydrogens [root] r.first (a.spacers.headD a.tip) ∧
    Senior m.withExplicitHydrogens [r.partner] (otherRingNeighbor r) (partnerH r) ∧
    ∀ cis, descriptor cis true true = (if cis then .Z else .E) :=
  ⟨EndocyclicFreshKeys.senior ad dom r a,other_end ad dom r,by intro c; cases c <;> rfl⟩

open private firstSenior? rootedReading? from TetraStereo.Engine.RingAlkeneConfiguration

def frame {m root} (r : Ring m root) (a : AlkylGraphPath.Arm m root) : RingAlkeneConfiguration.Frame :=
  ⟨root :: r.first :: r.rest ++ [r.partner],r.first,a.spacers.headD a.tip,otherRingNeighbor r,partnerH r⟩

private theorem selects {m p a b} (rank : Senior m [p] a b) : firstSenior? m p a b = some true := by
  obtain ⟨x,y,hx,hy,order⟩ := rank
  simp [firstSenior?,hx,hy,order]

/-- Interpret the public endpoint-rooted geometry reader, including
missing or degenerate coordinates, whenever its frame check finds this
cycle with the substituted endpoint first. -/
theorem geometry {m : RawMolecule} {root} (ad : m.Admissible) (dom : Ordinary m.withExplicitHydrogens)
    (r : Ring m root) (a : AlkylGraphPath.Arm m root) (ordered : root ≤ r.partner)
    (supported : RingAlkeneConfiguration.supported m.withExplicitHydrogens = true)
    (found : (RingAlkeneConfiguration.frame? m.withExplicitHydrogens root r.partner).map Subtype.val = some (frame r a))
    (g : SpatialConfiguration) (size : g.positions.length = m.withExplicitHydrogens.atomCount) :
    RingAlkeneConfiguration.endpointRootedBond? m.withExplicitHydrogens g root r.partner =
      ((frame r a).cis? (fun i => g.positions[i]?) root r.partner).map (fun c => if c then .Z else .E) := by
  obtain ⟨l,h,label⟩ := both_ends ad dom r a
  obtain ⟨f,hf,eq⟩ := Option.map_eq_some_iff.mp found
  have read (cis : Bool) : rootedReading? m.withExplicitHydrogens root r.partner (frame r a) cis = some (if cis then .Z else .E) := by
    simp only [rootedReading?,frame,selects l,selects h,bind,Option.bind_some,pure,label]
  have guardOK : (guard (RingAlkeneConfiguration.supported m.withExplicitHydrogens &&
      g.positions.length == m.withExplicitHydrogens.atomCount) : Option Unit) = some () := by simp [guard,supported,size]
  unfold RingAlkeneConfiguration.endpointRootedBond?
  dsimp only
  rw [guardOK,Nat.min_eq_left ordered,Nat.max_eq_right ordered,hf]
  change ((f.val.cis? (fun i => g.positions[i]?) root r.partner).bind
    (rootedReading? m.withExplicitHydrogens root r.partner f.val)) = _
  rw [eq]
  cases (frame r a).cis? (fun i => g.positions[i]?) root r.partner with
  | none => rfl
  | some c => exact read c

end EndocyclicFreshFace
assert_kernel_only EndocyclicFreshFace.both_ends
assert_kernel_only EndocyclicFreshFace.geometry
