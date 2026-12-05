import TetraStereo.Engine.RingInteriorCarbonRanks

/-! Compare every short address in a cage to a direct check on bond records.
Run a second, charged ring graph whose carbons have two different degrees. -/
namespace InteriorRankDomain
open TetraStereo.OneCenter TetraStereo.Engine

private def graph (atoms : List AtomSpec) (edges : List (Nat × Nat)) : RawMolecule :=
  { atoms := atoms, bonds := edges.map fun (u,v) => ⟨u,v,.single⟩ }

private def cage := graph (List.replicate 4 (.aliphatic .C) ++ List.replicate 4 (.aliphatic .H))
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4),(1,5),(2,6),(3,7)]

private def cation := graph ([{AtomSpec.aliphatic .C with charge := 1},.aliphatic .C,.aliphatic .C] ++
  List.replicate 5 (.aliphatic .H)) [(0,1),(1,2),(2,0),(0,3),(1,4),(1,5),(2,6),(2,7)]

private def neighbors (m : RawMolecule) (a : Nat) := m.bonds.filterMap fun b =>
  if b.source == a then some b.target else if b.target == a then some b.source else none

private def physicalNeighbors? (m : RawMolecule) (root : Nat) (steps : List Nat) : Option (List Nat) := do
  let mut seen := [root]
  let mut here := root
  for next in steps do
    guard (!seen.contains next && (neighbors m here).contains next)
    seen := next :: seen
    here := next
  let atom ← m.atoms[here]?
  let ns := neighbors m here
  guard (atom.element == .C && ns.length == 4)
  return ns

/-- All atom-index strings, including repetitions, nonedges and empty strings. -/
private def addresses (alphabet : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap fun a => (addresses alphabet n).map (a :: ·)

private def check (name : String) (m : RawMolecule) (paths : List (List Nat)) : IO Unit := do
  let mut passed := 0
  let mut refused := 0
  for root in List.range m.atomCount do
    for path in paths do
      let expected := physicalNeighbors? m root path
      for metric in [RingAuxiliaryClosureChoice.Metric.construction,.auxiliary] do
        match expected, RingRawForkExchange.rawRanks? m root path metric with
        | none,none => refused := refused + 1
        | some ns,some rs =>
          unless (rs.map RingAlkeneDonors.Ray.atom).Perm ns do
            throw (IO.userError s!"{name}: wrong ligand rows at {root} {path} {repr metric}")
          passed := passed + 1
        | _,_ => throw (IO.userError s!"{name}: domain mismatch at {root} {path} {repr metric}")
  IO.println s!"{name}: {passed} successful tables and {refused} expected refusals"

private theorem degree_classes :
    RingAlkeneConfiguration.supported cage = true ∧
    RingAlkeneConfiguration.supported cation = false ∧
    cation.stereochemicalAdmissible? = true := by decide +kernel

open private incident_iff from TetraStereo.Engine.RingValenceRankTotal

/-- The general theorem applies to every path in this charged fixture, even
though the neutral-carbon intake rejects the whole graph. -/
theorem cation_domain {root : Nat} (valid : root < cation.atomCount) (path : List Nat)
    (metric : RingAuxiliaryClosureChoice.Metric) :
    (∃ rs, RingRawForkExchange.rawRanks? cation root path metric = some rs) ↔
      (root :: path).Nodup ∧ (root :: path).IsChain (fun a b => 0 < cation.bondOrder a b) ∧
      cation.atomZAt (path.getLast?.getD root) = 6 ∧
      (cation.writtenNeighbors (path.getLast?.getD root)).length = 4 := by
  have admit := cation.stereochemicalAdmissible?_eq_true_iff.mp degree_classes.2.2
  have checked : cation.bonds.all (fun b => b.kind == ParsedBondKind.single) = true := by decide +kernel
  have single := fun b hb => beq_iff_eq.mp (List.all_eq_true.mp checked b hb)
  have census : ∀ a : Fin cation.atomCount, (cation.atomZAt a = 6 ↔ 1 < cation.incidentBondOrderSum a) := by
    decide +kernel
  apply RingInteriorCarbonRanks.separated_rank_domain admit (many := fun z => z == 6) _ single valid
  intro a ha
  exact beq_iff_eq.trans ((census ⟨a,ha⟩).trans (incident_iff admit.1 single ⟨a,ha⟩))

def run : IO Unit := do
  let paths := addresses (List.range 8) 3
  check "tetrahedrane" cage paths
  check "three- and four-coordinate ring carbons" cation paths

end InteriorRankDomain

assert_kernel_only InteriorRankDomain.cation_domain

def main : IO Unit := InteriorRankDomain.run
