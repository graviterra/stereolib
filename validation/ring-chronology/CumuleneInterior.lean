import TetraStereo.Engine.RingAlkeneAuxiliary

/-! Interior π copies in a terminal-normalized triene. All fixture calculations
start with explicit atoms, formal charges, bond orders and integer coordinates. -/
namespace CumuleneInteriorScreen
open TetraStereo.OneCenter

/-- A nonzero child count comes in threes on ordinary hydrocarbon branches,
including terminal hydrogen and closure copies, which contribute zero. -/
private theorem regular_sum (xs : List Nat) (h : ∀ n ∈ xs, 3 ∣ n) : 3 ∣ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact dvd_add (h _ (by simp)) (ih (fun n hn => h n (by simp [hn])))

theorem frontier_width (back out : List Nat)
    (hb : ∀ n ∈ back, 3 ∣ n) (ho : ∀ n ∈ out, 3 ∣ n) :
    2 + back.sum ≠ out.sum := by
  have b := regular_sum back hb
  have o := regular_sum out ho
  omega

private theorem lex_tie_length {α : Type} (cmp : α → α → Ordering) (xs ys : List α)
    (h : xs.compareLex cmp ys = .eq) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [List.compareLex]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.compareLex] at h
    | cons y ys =>
      cases c : cmp x y <;> simp [List.compareLex,c] at h
      exact congrArg Nat.succ (ih _ h)

private theorem prefix_decides {α : Type} (cmp : α → α → Ordering) (xs ys u v : List α)
    (lengths : xs.length = ys.length) (strict : xs.compareLex cmp ys ≠ .eq) :
    (xs ++ u).compareLex cmp (ys ++ v) = xs.compareLex cmp ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [List.compareLex]
  | cons x xs ih =>
    cases ys with
    | nil => simp at lengths
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at lengths
      cases c : cmp x y <;> simp_all [List.compareLex]

/-- At the first near-terminal frontier the incoming component has precisely
one two-child node. All remaining arities there, and all outgoing arities,
are multiples of three. The first differing Rule 1a prefix therefore fixes
the ordering for *any* later layers on either side. -/
theorem screened (a b : List (List RawMolecule.CanonicalAtomicEntry))
    (x y : List RawMolecule.CanonicalAtomicEntry)
    (u v : List (List RawMolecule.CanonicalAtomicEntry))
    (back out : List Nat) (len : a.length = b.length)
    (hb : ∀ n ∈ back, 3 ∣ n) (ho : ∀ n ∈ out, 3 ∣ n)
    (hx : x.length = 2 + back.sum) (hy : y.length = out.sum) :
    let cmp := RawMolecule.compareSparseCanonicalLayer RawMolecule.compareCIPAtomicLabel
    ((a ++ [x]) ++ u).compareLex cmp ((b ++ [y]) ++ v) =
      (a ++ [x]).compareLex cmp (b ++ [y]) ∧
      (a ++ [x]).compareLex cmp (b ++ [y]) ≠ .eq := by
  let cmp := RawMolecule.compareSparseCanonicalLayer RawMolecule.compareCIPAtomicLabel
  have last : cmp x y ≠ .eq := by
    intro eq
    have same := lex_tie_length _ _ _ eq
    exact frontier_width back out hb ho (hx.symm.trans (same.trans hy))
  have strict : (a ++ [x]).compareLex cmp (b ++ [y]) ≠ .eq := by
    induction a generalizing b with
    | nil => cases b <;> cases h : cmp x y <;> simp_all [List.compareLex]
    | cons z zs ih =>
      cases b with
      | nil => simp at len
      | cons w ws =>
        cases c : cmp z w <;> simp_all [List.compareLex]
  exact ⟨prefix_decides cmp _ _ _ _ (by simpa using len) strict, strict⟩
end CumuleneInteriorScreen
assert_kernel_only CumuleneInteriorScreen.screened

namespace CumuleneInterior
open TetraStereo.OneCenter TetraStereo.Engine
open private RingAlkeneAuxiliary.planWithCore? RingAlkeneAuxiliary.EndPlan.selection
  RingAlkeneAuxiliary.donorAxisReading? RingAlkeneAuxiliary.donorAxisFromTree? from TetraStereo.Engine.RingAlkeneAuxiliary

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private structure Sample where
  name : String
  seed : Nat
  atoms : List String
  charges : List Int
  bonds : List (List Nat)
  points : List (List Int)
  centres : List String
  jmol : List String
  deriving Lean.FromJson, Lean.ToExpr

private def table := include_str "random-rings/alkene-auxiliaries/interior-trienes.jsonl"
private def samples : Except String (List Sample) :=
  (table.splitOn "\n").filterMap (fun s => if s.isEmpty then none else some s) |>.mapM
    (fun s => Lean.Json.parse s >>= Lean.fromJson?)

private def molecule (s : Sample) : RawMolecule := {
  atoms := (s.atoms.zip s.charges).map fun (z,c) =>
    {AtomSpec.aliphatic (if z == "C" then .C else .H) with charge := c}
  bonds := s.bonds.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩ }

private def coordinates (s : Sample) (mirror : Bool) : SpatialConfiguration :=
  ⟨s.points.map fun p =>
    let v : CartesianPoint3 := ⟨(p[0]! : Int),(p[1]! : Int),(p[2]! : Int)⟩
    if mirror then v.reflectX else v⟩

elab "interiorSample%" name:str seed:num : term => do
  let .ok rows := samples | throwError "invalid triene table"
  let [r] := rows.filter (fun s => s.name == name.getString && s.seed == seed.getNat)
    | throwError "expected exactly one matching triene"
  return Lean.toExpr r

private def ethylRing := interiorSample% "ethylring" 41984
private def methylRing := interiorSample% "methylring" 41983
private def chain := [1,2,3,4]
private def edges := [(1,2),(2,3),(3,4)]
private def ends := [(1,2),(3,4)]

/-- Discriminating control for a terminal-only view. The direct axis neighbour
contributes its atomic number and has no descendants. All exterior branches
including returns keep their full topology. Used only for the Rule 1a probe. -/
private def capAtEnd : RawMolecule.CanonicalSourceTree → RawMolecule.CanonicalSourceTree
  | .node n cs => .node n (.ofList (cs.toList.filterMap fun c => match c with
      | .node h _ => if !RingCoreCopies.joins edges n.atom h.atom then some c
        else if h.forcedLeaf then none else some (.node h .nil)))

/-- The same two terminal bonds count once on both sides of this equality test.
The sole changed edge is C2=C3. The ligand approached from atom 5 toward the
terminal atom 4 changes sides of its competitor at the carbenium carbon 7. -/
theorem ethyl_comparison :
    let read := RingAlkeneAuxiliary.coreRayComparison? (molecule ethylRing) 4 [5] 4 7 edges
    let right := RingAlkeneAuxiliary.coreRayComparison? (molecule ethylRing) 4 [13] 4 15 edges
    read ends = some .gt ∧ read edges = some .lt ∧
    right ends = some .gt ∧ right edges = some .lt := by decide +kernel

/-- Substitution of methyl for ethyl makes the ordering independent of the interior π pair. -/
theorem methyl_comparison :
    let read := RingAlkeneAuxiliary.coreRayComparison? (molecule methylRing) 4 [5] 4 7 edges
    read ends = some .gt ∧ read edges = some .gt := by decide +kernel

/-- The ordered donor frames in the two directions around the ring. The first
rank at each near donor is the only entry affected by the interior bond. -/
private def ringDonors (keep : Bool) : RingAlkeneDonors.End :=
  let nearLeft := if keep then [4,7,6,25] else [7,4,6,25]
  let nearRight := if keep then [4,15,14,40] else [15,4,14,40]
  .ordered [nearLeft,[7,12,11,34],[15,20,19,49],[15,14,4,40]]
           [nearRight,[15,20,19,49],[7,12,11,34],[7,6,4,25]]

private def computedDonors? (m : RawMolecule) (keep : Bool) := do
  let chosen := if keep then ends else edges
  let project := RingCoreCopies.project (RingCoreCopies.joins edges) (RingCoreCopies.joins chosen)
  let plan ← RingAlkeneAuxiliary.planWithCore? m (fun _ _ _ => some none) project 4 3
  return RingAlkeneAuxiliary.EndPlan.selection plan

private def ringGeometry (keep mirror : Bool) : Option BlueBookP91.Descriptor := do
  let geom := fun i => (coordinates ethylRing mirror).positions[i]?
  let wins ← (ringDonors keep).first? geom
  guard ((← (ringDonors keep).first? (LocalizedGenericMarkedRecalculation.mirror geom)) == wins)
  let (senior,junior) := if wins then (5,13) else (13,5)
  let cis ← RingMonoalkeneReport.Exocyclic.cisArm? geom 1 4 0 24 senior junior
  return if cis then .capitalZ else .capitalE

/-- The rank switch at the near donors exchanges E and Z, including all four
terminal side products and the reflection test for ordinary descriptors. -/
theorem ring_donor_geometry (mirror : Bool) :
    ringGeometry true mirror = some .capitalE ∧ ringGeometry false mirror = some .capitalZ := by
  cases mirror <;> decide +kernel

private def label : Option BlueBookP91.Descriptor → String
  | some .seqCis => "seqCis" | some .seqTrans => "seqTrans"
  | some .capitalE => "E" | some .capitalZ => "Z" | none => "tie" | some d => reprStr d

private def reversedMolecule (m : RawMolecule) : RawMolecule :=
  let rev := fun i => m.atomCount - 1 - i
  {m with atoms := m.atoms.reverse, bonds := m.bonds.reverse.map fun b =>
    {b with source := rev b.target, target := rev b.source}}

/-- A single switch from the retained baseline can appear harmless at every bond;
the executable certificate must still locate a decisive switch on another background.
The alternate reading in this control becomes unavailable. -/
theorem interacting_switches :
    let a := (1,2)
    let b := (2,3)
    RingCorePolicyChange.audit? [a,b] (fun s => if s.length == 2 then none else some true) =
      some (.sensitive true ⟨[a],b,none⟩) := by decide +kernel

def replay : IO Unit := do
  let rows ← IO.ofExcept samples
  let expected := ["ethyl","methyl","ethylring","methylring"].flatMap fun s => [(s,41983),(s,41984)]
  unless rows.map (fun r => (r.name,r.seed)) == expected do throw (IO.userError "missing triene")
  for s in rows do
    let m := molecule s
    if s.name == "ethylring" && s.seed == 41984 then
      for keep in [false,true] do
        unless computedDonors? m keep == some (5,13,ringDonors keep) do
          throw (IO.userError "raw donor priorities disagree with the four signed frames")
    let reversed := reversedMolecule m
    let neutral := {m with atoms := m.atoms.map fun a => {a with charge := 0}}
    unless (RingCoreCopies.chainWith? neutral 1 4 true).isNone do throw (IO.userError "neutral underfilled carbon accepted")
    for mirror in [false,true] do
      let g := coordinates s mirror
      let actual := RingAlkeneAuxiliary.cumuleneDescriptorFromRaw? m g 1 4
      let retained := RingAlkeneAuxiliary.donorAxisReading? m g chain edges ends
      let suppressed := RingAlkeneAuxiliary.donorAxisReading? m g chain edges edges
      let capped := RingAlkeneAuxiliary.donorAxisFromTree? m g chain capAtEnd
      let audit := RingAlkeneAuxiliary.interiorInvariantCumuleneFromRaw? m g 1 4
      let distinguish := s.name.startsWith "ethyl" && s.seed == 41984
      let diagnosis := RingAlkeneAuxiliary.cumuleneInteriorAudit? m g 1 4
      match diagnosis with
      | some (.sensitive before change) =>
        unless distinguish && actual == some before && change.background.isEmpty &&
            change.bond == (2,3) && change.afterReading == suppressed &&
            RingAlkeneAuxiliary.cumuleneInteriorChoice? m g 1 4 [change.bond] == suppressed do
          throw (IO.userError s!"incorrect single-bond witness for {s.name} {s.seed}")
      | some (.invariant d) =>
        unless !distinguish && some d == actual do throw (IO.userError "incorrect invariant reading")
      | none =>
        unless actual.isNone && !distinguish do throw (IO.userError "assigned cumulene had no diagnosis")
      unless (retained != suppressed) == distinguish && actual == retained &&
          audit == (if distinguish then none else actual) &&
          s.jmol[mirror.toNat]? == some (label capped) &&
          s.centres[mirror.toNat]? == some (label actual) &&
          RingAlkeneAuxiliary.cumuleneDescriptorFromRaw? m g 4 1 == actual &&
          RingAlkeneAuxiliary.cumuleneDescriptorFromRaw? reversed ⟨g.positions.reverse⟩
            (m.atomCount-2) (m.atomCount-5) == actual do
        throw (IO.userError s!"{s.name} {s.seed} reflection={mirror}: {label actual}, {label suppressed}")
  IO.println "8 trienes, 16 coordinate readings, all 32 public endpoint orders plus 16 atom-renumbered replays and the capped-neighbour control"

end CumuleneInterior
assert_kernel_only CumuleneInterior.ring_donor_geometry
assert_kernel_only CumuleneInterior.interacting_switches
assert_kernel_only CumuleneInterior.ethyl_comparison
assert_kernel_only CumuleneInterior.methyl_comparison

def main := CumuleneInterior.replay
