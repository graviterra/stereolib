import TetraStereo.Engine.RingAlkeneAuxiliary
import TetraStereo.OneCenter.RawLocalizedActualConstructedKeyTransport
import TetraStereo.OneCenter.ConstitutionAutomorphismSemantics

/-! The two focus carbons have one fewer incidence each when their shared
edge is counted once. This distinguishes the incoming ray of an exterior
tetrahedral donor from every outward ray by complete Rule 1a alone. -/
namespace AlkeneDonorDirection
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneLocality
open RawLocalizedActualConstructedKeyTransport
open private RingAlkeneLocality.assemble RingAlkeneLocality.leaf from TetraStereo.Engine.RingAlkeneLocality

def mass (layers : Layers) := (layers.map List.length).sum

private theorem assemble_mass (z : Nat) (cs : List Layers) :
    mass (RingAlkeneLocality.assemble z cs) = 1 + (cs.map mass).sum := by
  let before := fun (a b : Layers) =>
    RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel a b != .lt
  let ss := sortDescBy before cs
  let height := ss.foldl (fun n k => max n k.length) 0
  have bound (k : Layers) (hk : k ∈ ss) : k.length ≤ height := by
    dsimp [height]
    rw [← List.foldl_map (f := List.length)]
    exact le_foldl_max_of_mem _ 0 _ (List.mem_map_of_mem hk)
  conv_lhs =>
    unfold mass RingAlkeneLocality.assemble RingAlkeneLocality.leaf
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_map,Function.comp_def,
      List.sum_cons,List.length_cons,List.length_nil]
  change 1 + (((List.range height).map fun d =>
      (ss.zipIdx.flatMap fun (k,i) => RawMolecule.prefixCanonicalAtomicLayer i (k.getD d [])).length).sum)
      = 1 + (cs.map mass).sum
  congr 1
  simp only [List.length_flatMap, RawMolecule.prefixCanonicalAtomicLayer,List.length_map]
  trans ((List.range height).map fun d => (ss.map fun k => (k.getD d []).length).sum).sum
  · congr 1
    apply List.map_congr_left
    intro d _
    exact sum_map_zipIdx_fst (fun k : Layers => (k.getD d []).length) ss 0
  rw [sum_comm_nat]
  trans (ss.map mass).sum
  · congr 1
    apply List.map_congr_left
    intro k hk
    exact sum_range_getD_length k height (bound k hk)
  exact ((sortDescBy_perm before cs).map mass).sum_eq

abbrev Tree := RingEndocyclicCoreCut.Tree
/-- Complete outward trees branch in threes. The partner has two exterior
children. At the near focus the incoming tree contains that partner and the
other exterior arm. Each successive cut adds the two outward siblings. The
permutations admit every stored order of the incident bonds. -/
inductive RayShape : Nat → Tree → Nat → Prop where
  | tip (d atom : Nat) : RayShape d (.node atom []) 1
  | outward : RayShape d a 1 → RayShape d b 1 → RayShape d c 1 →
      RayShape (d+1) (.node v [a,b,c]) 1
  | partner : RayShape d a 1 → RayShape d b 1 → RayShape (d+1) (.node v [a,b]) 0
  | firstCut : RayShape d a 0 → RayShape d b 1 → rays.Perm [a,b] →
      RayShape (d+1) (.node v rays) 2
  | nextCut : RayShape d a 2 → RayShape d b 1 → RayShape d c 1 → rays.Perm [a,b,c] →
      RayShape (d+1) (.node v rays) 2

theorem ray_residue (m : RawMolecule) (h : RayShape d t r) :
    mass (atomicLayers m d t) % 3 = r := by
  induction h with
  | tip d a => cases d <;> rfl
  | outward _ _ _ a b c =>
    simp only [atomicLayers, assemble_mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | partner _ _ a b =>
    simp only [atomicLayers, assemble_mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | firstCut _ _ p a b =>
    simp only [atomicLayers, assemble_mass,List.map_map]
    rw [(p.map _).sum_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply]
    omega
  | nextCut _ _ _ p a b c =>
    simp only [atomicLayers, assemble_mass,List.map_map]
    rw [(p.map _).sum_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply]
    omega

private theorem weight_of_tie {α : Type*} (cmp : α → α → Ordering) (weight : α → Nat)
    (same : ∀ x y, cmp x y = .eq → weight x = weight y) (xs ys : List α)
    (h : xs.compareLex cmp ys = .eq) : (xs.map weight).sum = (ys.map weight).sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [List.compareLex]
  | cons a as ih =>
    cases ys with
    | nil => simp [List.compareLex] at h
    | cons b bs =>
      cases e : cmp a b <;> simp [List.compareLex,e] at h
      exact congrArg₂ (· + ·) (same _ _ e) (ih _ h)

theorem rule1a_separates (m : RawMolecule) (back : RayShape d x 2) (child : RayShape d y 1) :
    RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
      (atomicLayers m d x) (atomicLayers m d y) ≠ .eq := by
  intro eq
  have same (a b : List RawMolecule.CanonicalAtomicEntry)
      (h : RawMolecule.compareSparseCanonicalLayer RawMolecule.compareCIPAtomicLabel a b = .eq) :
      a.length = b.length := by
    have H := weight_of_tie _ (fun _ => 1) (fun _ _ _ => rfl) a b h
    simpa using H
  have equal := weight_of_tie _ List.length same _ _ eq
  have hx := ray_residue m back
  have hy := ray_residue m child
  change mass _ = mass _ at equal
  omega

/-- Recognizers return proofs of the shape at the exact comparison depth.
The cut operation puts the previous incoming component first, once the
exterior path has left the near focus. -/
def outward? : (d : Nat) → (t : Tree) → Option (PLift (RayShape d t 1))
  | d,.node a [] => some ⟨.tip d a⟩
  | d+1,.node _ [a,b,c] => do
    let x ← outward? d a
    let y ← outward? d b
    let z ← outward? d c
    return ⟨.outward x.down y.down z.down⟩
  | _,_ => none

private def partner? : (d : Nat) → (t : Tree) → Option (PLift (RayShape d t 0))
  | d+1,.node _ [a,b] => do
    let x ← outward? d a
    let y ← outward? d b
    return ⟨.partner x.down y.down⟩
  | _,_ => none

def incoming? : (d : Nat) → (t : Tree) → Option (PLift (RayShape d t 2))
  | d+1,.node _ [a,b] => do
    if let some x := partner? d a then
      let y ← outward? d b
      return ⟨.firstCut x.down y.down (.refl _)⟩
    let x ← partner? d b
    let y ← outward? d a
    return ⟨.firstCut x.down y.down (.swap _ _ _)⟩
  | d+1,.node _ [a,b,c] => do
    let x ← incoming? d a
    let y ← outward? d b
    let z ← outward? d c
    return ⟨.nextCut x.down y.down z.down (.refl _)⟩
  | _,_ => none

end AlkeneDonorDirection
assert_kernel_only AlkeneDonorDirection.rule1a_separates


/-! Molecular proofs for a four-donor ring and the two-ended Blue Book example. -/
namespace RingDonorWitness
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
private def fromEdges (carbons : Nat) (edges : List (Nat × Nat)) : RawMolecule :=
  RawMolecule.withExplicitHydrogens {
    atoms := List.replicate carbons (.aliphatic .C)
    bonds := ⟨0,1,.double⟩ :: edges.map fun (a,b) => ⟨a,b,.single⟩}
private def four := fromEdges 12 [(1,2),(0,3),(3,4),(4,5),(5,6),(6,7),(7,0),(3,8),(4,9),(6,10),(7,11)]
private def both := fromEdges 16 [(0,2),(2,3),(3,4),(4,5),(5,6),(6,0),(1,7),(7,8),(8,9),(9,10),(10,11),(11,1),
  (4,12),(9,13),(12,14),(13,15)]
private def fourPlan := BondPlan.coupled ⟨0,1,3,7,2,12⟩
  (.ordered [[4,0,8,16],[3,5,9,17],[7,5,10,20],[6,11,0,21]] [[6,0,11,21],[7,5,10,20],[3,5,9,17],[4,8,0,16]]) .ranked
private def bothPlan := BondPlan.coupled ⟨0,1,2,6,7,11⟩
  (.hands [3,5,12,20] [5,3,12,20]) (.hands [8,10,13,29] [10,8,13,29])
private def bits (m : RawMolecule) (c : Option Bool) : Readings := (frames m).map fun f => (f,c)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

open private RingAlkeneAuxiliary.planEnd? RingAlkeneAuxiliary.lookup RingAlkeneAuxiliary.Frame.expand from TetraStereo.Engine.RingAlkeneAuxiliary
/- A monoalkene arm contains no remote double-bond observations. Fix the
input function independently of coordinates when reducing the graph. -/
private def blank : RingAlkeneAuxiliary.Frame → Option Bool := fun _ => none
open private RingAlkeneAuxiliary.EndPlan RingAlkeneAuxiliary.EndPlan.ordered RingAlkeneAuxiliary.EndPlan.ranked
 RingAlkeneAuxiliary.EndPlan.shared from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem fourEnd : RingAlkeneAuxiliary.planEnd? four blank 0 1 = some (RingAlkeneAuxiliary.EndPlan.ordered 3 7
  [[4,0,8,16],[3,5,9,17],[7,5,10,20],[6,11,0,21]] [[6,0,11,21],[7,5,10,20],[3,5,9,17],[4,8,0,16]]) := by decide +kernel
private theorem leftEnd : RingAlkeneAuxiliary.planEnd? both blank 0 1 = some (RingAlkeneAuxiliary.EndPlan.shared 2 6 4 3 [3,5,12,20] [5,3,12,20]) := by decide +kernel
private theorem rightEnd : RingAlkeneAuxiliary.planEnd? both blank 1 0 = some (RingAlkeneAuxiliary.EndPlan.shared 7 11 9 3 [8,10,13,29] [10,8,13,29]) := by decide +kernel

open private RingAlkeneAuxiliary.assembleEnds? RingAlkeneAuxiliary.EndPlan.selection RingAlkeneAuxiliary.planEnd_independent RingAlkeneAuxiliary.Frame.row RingAlkeneAuxiliary.Frame.col
  RingAlkeneAuxiliary.Frame.rev from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem away_blank (f : RingAlkeneAuxiliary.Frame) (p : Nat) (v : Option Bool) (inc : f.p = p ∨ f.q = p) :
    AgreeAway p (RingAlkeneAuxiliary.lookup (RingAlkeneAuxiliary.Frame.expand f v)) blank := by
  intro t hp hq
  have missing : (RingAlkeneAuxiliary.Frame.expand f v).lookup t = none := by
    apply List.lookup_eq_none_iff.mpr
    intro z hz
    simp only [RingAlkeneAuxiliary.Frame.expand,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h | h | h | h | h | h | h | h <;> subst z <;>
      simp only [bne_iff_ne] <;> intro e <;> subst t <;>
      simp_all [RingAlkeneAuxiliary.Frame.row,RingAlkeneAuxiliary.Frame.col,RingAlkeneAuxiliary.Frame.rev]
  simp [RingAlkeneAuxiliary.lookup,missing,blank]

private def admitted (m : RawMolecule) :=
  RingAlkeneConfiguration.supported m && m.atoms.all (fun a => a.element == .C || a.element == .H) && m.bondOrder 0 1 == 2

private theorem fourOK : admitted four = true := by decide +kernel
private theorem bothOK : admitted both = true := by decide +kernel
private theorem rightFour : RingAlkeneAuxiliary.planEnd? four blank 1 0 =
    some (RingAlkeneAuxiliary.EndPlan.ranked 2 12) := by decide +kernel

private theorem monoPlan (m : RawMolecule) (a b x y : Nat) (ok : admitted m = true)
    (fr : frames m = [⟨0,1,a,b,x,y⟩]) (v : Option Bool)
    (l r : RingAlkeneAuxiliary.EndPlan)
    (left : RingAlkeneAuxiliary.planEnd? m blank 0 1 = some l)
    (right : RingAlkeneAuxiliary.planEnd? m blank 1 0 = some r) :
    bondPlan? m (bits m v) 0 1 = RingAlkeneAuxiliary.assembleEnds?
      (RingAlkeneAuxiliary.lookup (RingAlkeneAuxiliary.Frame.expand ⟨0,1,a,b,x,y⟩ v)) 0 1 l r := by
  let f : RingAlkeneAuxiliary.Frame := ⟨0,1,a,b,x,y⟩
  have ltr := (RingAlkeneAuxiliary.planEnd_independent m 0 1 _ _ (away_blank f 0 v (Or.inl rfl))).trans left
  have rtl := (RingAlkeneAuxiliary.planEnd_independent m 1 0 _ _ (away_blank f 1 v (Or.inr rfl))).trans right
  unfold admitted at ok
  simp only [bondPlan?,bits,fr,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Nat.min_eq_left (by decide : 0 ≤ 1),Nat.max_eq_right (by decide : 0 ≤ 1),beq_self_eq_true,Bool.and_true,ok,guard_true,Option.bind_eq_bind]
  rw [ltr,rtl]
  rfl

theorem four_plan (v : Option Bool) : bondPlan? four (bits four v) 0 1 = some fourPlan := by
  exact monoPlan four 3 7 12 2 fourOK (by decide +kernel) v _ _ fourEnd rightFour

theorem both_plan (v : Option Bool) : bondPlan? both (bits both v) 0 1 = some bothPlan := by
  exact monoPlan both 2 6 7 11 bothOK (by decide +kernel) v _ _ leftEnd rightEnd

open private RingAlkeneAuxiliary.comparisonRoot? RingAlkeneAuxiliary.tetraOrderIn?
  RingAlkeneAuxiliary.tetraOrder? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- The first donor in the four-methyl ring reverses its two senior rays
if a parallel multiple-bond copy is added to the internal edge of the core. -/
theorem core_copy_changes_rank : (do
    let root ← RingAlkeneAuxiliary.comparisonRoot? four 0
    let donor : RawMolecule.CanonicalBranchNode := ⟨3,0,[3,0],.realAtom⟩
    return (← RingAlkeneAuxiliary.tetraOrder? four root donor,
      ← RingAlkeneAuxiliary.tetraOrderIn? four root donor)) =
      some ([4,0,8,16],[0,4,8,16]) := by decide +kernel

private theorem coordinates_of_plan (m : RawMolecule) (g : SpatialConfiguration)
    (f : RingAlkeneAuxiliary.Frame) (plan : BondPlan) (fs : frames m = [f]) (sz : g.positions.length = m.atomCount)
    (h : ∀ v, bondPlan? m (bits m v) 0 1 = some plan) :
    stereoFromRaw? m g 0 1 = plan.outcome? (fun i => g.positions[i]?) := by
  have sel := h (f.measure fun i => g.positions[i]?)
  simp only [bits,fs,List.map_cons,List.map_nil] at sel
  simp only [stereoFromRaw?,sz,beq_self_eq_true,guard_true,fs,List.map_cons,List.map_nil,
    sel,Option.bind_some,Option.bind_eq_bind]
  rfl

theorem four_coordinates (g : SpatialConfiguration) (sz : g.positions.length = four.atomCount) :
    stereoFromRaw? four g 0 1 = fourPlan.outcome? (fun i => g.positions[i]?) :=
  coordinates_of_plan four g ⟨0,1,3,7,12,2⟩ fourPlan (by decide +kernel) sz four_plan

theorem both_coordinates (g : SpatialConfiguration) (sz : g.positions.length = both.atomCount) :
    stereoFromRaw? both g 0 1 = bothPlan.outcome? (fun i => g.positions[i]?) :=
  coordinates_of_plan both g ⟨0,1,2,6,7,11⟩ bothPlan (by decide +kernel) sz both_plan

/-- Faces in IUPAC P-93.5.1.4.2.2 example 4. The two published senior rays
are on opposite sides; both R/S pairs reverse on reflection. -/
theorem diethyl_bluebook (g : SpatialConfiguration) (sz : g.positions.length = both.atomCount)
    (left : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [3,5,12,20] = some .R)
    (right : LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?) [8,10,13,29] = some .S)
    (cis : RingAlkeneAuxiliary.Frame.measure ⟨0,1,2,6,7,11⟩ (fun i => g.positions[i]?) = some true) :
    stereoFromRaw? both g 0 1 = some (.alkene .E) := by
  have left' := LocalizedMarkedTerminalGaugeSwap.readback_swap12 (fun i => g.positions[i]?) 3 5 12 20
  have right' := LocalizedMarkedTerminalGaugeSwap.readback_swap12 (fun i => g.positions[i]?) 8 10 13 29
  rw [left] at left'
  rw [right] at right'
  rw [both_coordinates g sz]
  simp only [bothPlan,BondPlan.outcome?,RingAlkeneDonors.End.first?,
    LocalizedGenericMarkedRecalculation.readback_mirror,left,left',right,right',cis]
  rfl

end RingDonorWitness
assert_kernel_only RingDonorWitness.four_plan
assert_kernel_only RingDonorWitness.both_plan
assert_kernel_only RingDonorWitness.core_copy_changes_rank
assert_kernel_only RingDonorWitness.four_coordinates
assert_kernel_only RingDonorWitness.both_coordinates
assert_kernel_only RingDonorWitness.diethyl_bluebook

namespace DonorReplay
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
structure Sample where
  seed : Nat
  points : List (List Int)
  jmol : List String
  deriving Lean.FromJson
structure Graph where
  name : String
  carbons : Nat
  bonds : List (List Nat)
  samples : List Sample
  deriving Lean.FromJson

def molecule (t : Graph) (size : Nat) : RawMolecule where
  atoms := List.replicate t.carbons (.aliphatic .C) ++ List.replicate (size-t.carbons) (.aliphatic .H)
  bonds := t.bonds.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩

private def spatial (points : List (List Int)) : SpatialConfiguration :=
  ⟨points.map fun p => ⟨(p[0]! : Int),(p[1]! : Int),(p[2]! : Int)⟩⟩

elab "diethylCoordinates%" : term => do
  let data := include_str "random-rings/alkene-auxiliaries/donor-panels.jsonl"
  let graphs ← (data.splitOn "\n" |>.filter (!·.isEmpty)).mapM fun line =>
    Lean.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Graph))
  let [g] := graphs.filter (fun g => g.name == "bluebook") | throwError "diethyl graph missing or repeated"
  let [s] := g.samples.filter (fun s => s.seed == 76192) | throwError "published face geometry missing or repeated"
  return Lean.toExpr s.points

private def diethylSample := spatial diethylCoordinates%

theorem saved_diethyl : stereoFromRaw? RingDonorWitness.both diethylSample 0 1 = some (.alkene .E) := by
  apply RingDonorWitness.diethyl_bluebook <;> decide +kernel

def symbol : Option StereoOutcome → String
  | some (.alkene .E) => "E"
  | some (.alkene .Z) => "Z"
  | some (.enantiomorphicDoubleBond .seqCis) => "z"
  | some (.enantiomorphicDoubleBond .seqTrans) => "e"
  | none => "-"
  | some other => reprStr other

open private RingAlkeneAuxiliary.comparisonRoot? RingAlkeneAuxiliary.donorRoot
  RingAlkeneAuxiliary.children RingAlkeneAuxiliary.source RingAlkeneAuxiliary.cut
  RingAlkeneAuxiliary.tetraCandidate RingAlkeneAuxiliary.forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Test the structural hypothesis on each real candidate, including each
separate occurrence of a shared donor. Count certificates independently of
the coordinates and the stored descriptor. -/
private def checkDirection (m : RawMolecule) : Nat → RawMolecule.CanonicalSourceTree →
    RawMolecule.CanonicalSourceTree → IO Nat
  | 0,_,_ => throw (IO.userError "incomplete exterior path")
  | k+1,back,t => do
    let n := RingAlkeneAuxiliary.source t
    let kids := RingAlkeneAuxiliary.children t
    let d := 2*m.atomCount+3
    let candidate := RingAlkeneAuxiliary.tetraCandidate m n
    if candidate then
      let parentRay := RingAlkeneAuxiliary.forwardTree back
      unless (AlkeneDonorDirection.incoming? d parentRay).isSome &&
          kids.all (fun c => (AlkeneDonorDirection.outward? d (RingAlkeneAuxiliary.forwardTree c)).isSome) do
        throw (IO.userError s!"uncertified incoming or outward ray at {repr n}")
    let counts ← kids.mapM fun c => checkDirection m k (RingAlkeneAuxiliary.cut t c (some back)) c
    return counts.sum + candidate.toNat

private def directionCount (m : RawMolecule) : IO Nat := do
  let mut total := 0
  for (p,q) in [(0,1),(1,0)] do
    let some raw := RingAlkeneAuxiliary.comparisonRoot? m p | throw (IO.userError "missing comparison root")
    let root := RingAlkeneAuxiliary.donorRoot m raw
    let exterior := (RingAlkeneAuxiliary.children root).filter fun c => (RingAlkeneAuxiliary.source c).atom != q
    for c in exterior do
      total := total + (← checkDirection m (m.atomCount+2) (RingAlkeneAuxiliary.cut root c none) c)
  return total

/-- Exercise the public coordinate endpoint, then reverse the atom IDs, the
bond table and the direction of every bond. -/
def run : IO Unit := do
  let rows := (include_str "random-rings/alkene-auxiliaries/donor-panels.jsonl").splitOn "\n"
  let mut counts := []
  let mut certificates := 0
  for line in rows.filter (fun line => !line.isEmpty) do
    let graph ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Graph))
    let some sample := graph.samples.head? | throw (IO.userError "empty donor panel")
    certificates := certificates + (← directionCount (molecule graph sample.points.length))
    for s in graph.samples do
      let n := s.points.length
      let m := molecule graph n
      let rev := fun i => n-1-i
      let permuted : RawMolecule := {
        atoms := m.atoms.reverse
        bonds := m.bonds.reverse.map fun b => ⟨rev b.target,rev b.source,b.kind⟩ }
      let coords := spatial s.points
      for mirror in [false,true] do
        let points := if mirror then coords.positions.map CartesianPoint3.reflectX else coords.positions
        let expected := s.jmol[mirror.toNat]!
        let result := symbol (stereoFromRaw? m ⟨points⟩ 0 1)
        let renamed := symbol (stereoFromRaw? permuted ⟨points.reverse⟩ (rev 1) (rev 0))
        unless result == expected && renamed == expected do
          throw (IO.userError s!"{graph.name} {s.seed} mirror={mirror}: {result}, {renamed}, expected {expected}")
    counts := counts ++ [(graph.name,graph.samples.length)]
  unless counts == [("four",16),("paired",16),("shared",4),("endo",16),("bluebook",4),
      ("mixed",32),("population",16),("dependent",64)] do
    throw (IO.userError s!"incomplete donor panels {counts}")
  unless certificates == 68 do throw (IO.userError s!"unexpected donor occurrence count {certificates}")
  IO.println "68 donor direction certificates, 168 coordinate tables, 336 bond assignments or ties and 336 renumbered replays"

end DonorReplay

assert_kernel_only DonorReplay.saved_diethyl

def main := DonorReplay.run
