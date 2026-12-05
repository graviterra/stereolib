import TetraStereo.Engine.RingMancudePositions

namespace TetraStereo.Engine.RingCycloalkylPendant
open OneCenter RawMolecule RingSilentPair
open private trace? carbons hydrogens from TetraStereo.Engine.RingMonoalkeneReport
open private exchange from TetraStereo.Engine.RingSilentPair

/-- Untagged ordinary atom, allowing either spelling of zero attached H. -/
private def ordinary (m : RawMolecule) (i : Nat) (e : Element) :=
  (m.atomAt? i).any fun a => a.element == e && a.charge == 0 && !a.aromatic &&
    a.isotope?.isNone && a.explicitHydrogens == 0 && a.tetrahedral?.isNone

/-- Local valence and both indistinguishable terminal hydrogens are checked
on the physical graph. The ordered path can be a tether or a ring arc. -/
def MethylenePath (m : RawMolecule) (prev : Nat) (xs : List Nat) (last : Nat) : Prop :=
  match xs with
  | [] => True
  | x :: rest =>
    (∃ h ∈ m.writtenNeighbors x, ∃ j ∈ m.writtenNeighbors x,
      ordinary m x .C ∧ ordinary m h .H ∧ ordinary m j .H ∧
      Neighbors m x [prev,rest.headD last,h,j] ∧ Neighbors m h [x] ∧ Neighbors m j [x]) ∧
    MethylenePath m x rest last

private def pathOK (m : RawMolecule) (prev : Nat) (xs : List Nat) (last : Nat) :
    Decidable (MethylenePath m prev xs last) := by
  cases xs with
  | nil => exact isTrue trivial
  | cons x rest =>
    letI := pathOK m x rest last
    unfold MethylenePath
    infer_instance

attribute [local instance] pathOK

structure Cycle where
  tether : List Nat
  tip : Nat
  arc : List Nat
  a : Nat
  b : Nat
  h : Nat

def Cycle.previous (c : Cycle) (donor : Nat) := c.tether.getLast?.getD donor
def Cycle.incident (c : Cycle) (donor : Nat) := [c.previous donor,c.a,c.b,c.h]
def Cycle.support (m : RawMolecule) (c : Cycle) := c.arc ++ c.arc.flatMap (hydrogens m)

/-- The ring has one substituted CH. A complete list of its other carbons
and of the tether carbons consists of methylenes with two terminal H. -/
def Realizes (m : RawMolecule) (donor start : Nat) (c : Cycle) : Prop :=
  (donor :: c.tip :: (c.tether ++ c.arc)).Nodup ∧ c.tether.headD c.tip = start ∧
  c.arc.head? = some c.a ∧ c.arc.getLast? = some c.b ∧ c.a ≠ c.b ∧
  ordinary m c.tip .C ∧ ordinary m c.h .H ∧
  Neighbors m c.tip (c.incident donor) ∧ Neighbors m c.h [c.tip] ∧
  MethylenePath m donor c.tether c.tip ∧ MethylenePath m c.tip c.arc c.tip

instance {m donor start c} : Decidable (Realizes m donor start c) := by unfold Realizes; infer_instance

structure Certificate (m : RawMolecule) (donor start : Nat) where
  cycle : Cycle
  physical : Realizes m donor start cycle
  twins : ∀ x ∈ cycle.tether ++ cycle.arc, (RingTerminalPair.check? m x).isSome
  reflection : Equiv.Perm (RingSilentPair.Atom m)
  exchanges : RingSilentPair.Symmetry m cycle.tip cycle.a cycle.b (cycle.incident donor)
    (cycle.support m) reflection

/-- Try reversing the physical cycle and pair corresponding H atoms. The
proposed permutation must preserve the entire molecular graph, swap just
the two incident ring directions, and fix the external incident atoms. -/
def check? (m : RawMolecule) (donor start : Nat) : Option (Certificate m donor start) := do
  let (stem,tip) ← trace? m m.atomCount donor start
  let [a,b] := (carbons m tip).erase (stem.getLast?.getD donor) | none
  let [h] := hydrogens m tip | none
  let (arc,stop) ← trace? m m.atomCount tip a
  guard (stop == tip)
  let c : Cycle := ⟨stem,tip,arc,a,b,h⟩
  if good : Realizes m donor start c then
    let pairs := ((arc.zip arc.reverse).take (arc.length/2)).flatMap fun (x,y) =>
      (x,y) :: (hydrogens m x).zip (hydrogens m y)
    let e := exchange m pairs
    if ok : (∀ x ∈ c.tether ++ c.arc, (RingTerminalPair.check? m x).isSome = true) ∧
        RingSilentPair.Symmetry m tip a b (c.incident donor) (c.support m) e then
      return ⟨c,good,ok.1,e,ok.2⟩
    else none
  else none

theorem Certificate.graph_exchange {m donor start} (c : Certificate m donor start) :
    c.reflection ∈ m.toMoleculeGraph.Aut :=
  ⟨fun x => congrArg (fun a : AtomSpec => a.element.atomicNumber) (c.exchanges.1 x).1,
    fun x => (c.exchanges.1 x).2,fun x => congrArg AtomSpec.charge (c.exchanges.1 x).1,c.exchanges.2.1⟩

open LocalizedGenericMarkedRecalculation LocalizedMarkedTerminalGaugeSwap

def Certificate.image {m donor start} (c : Certificate m donor start) (x : Nat) :=
  if h : x < m.atomCount then (c.reflection ⟨x,h⟩).val else x

/-- The actual molecular reflection reverses the local hand for every
ordering of the four incident atoms and every nondegenerate geometry. -/
theorem Certificate.tip_hand {m donor start} (c : Certificate m donor start) (g : Geometry)
    {row : List Nat} (all : row.Perm (c.cycle.incident donor)) :
    readback? g (row.map c.image) = (readback? g row).map RS.swap := by
  obtain ⟨_,_,_,_,distinct,_,_,ns,_,_,_⟩ := c.physical
  have same : row.map c.image = row.map (swapAtom c.cycle.a c.cycle.b) := by
    apply List.map_congr_left
    intro x hx
    have mem := all.mem_iff.mp hx
    exact (show c.image x = (c.reflection ⟨x,ns.2.1 _ mem⟩).val by simp [image,ns.2.1 _ mem]).trans
      (c.exchanges.2.2.2.1 ⟨x,ns.2.1 _ mem⟩ mem)
  rw [same]
  exact readback_swapAtom g _ _ distinct row (all.nodup_iff.mpr ns.1) all.length_eq
    (all.mem_iff.mpr (by simp [Cycle.incident])) (all.mem_iff.mpr (by simp [Cycle.incident]))

/-- Every other pendant carbon admits its own terminal-ligand exchange.
The exchange fixes every ligand incident at every other atom. -/
theorem Certificate.methylene_exchange {m donor start} (c : Certificate m donor start)
    {x : Nat} (hx : x ∈ c.cycle.tether ++ c.cycle.arc) :
    ∃ cert : RingTerminalPair.Certificate m x, Equiv.swap cert.left cert.right ∈ m.toMoleculeGraph.Aut ∧
      ∀ k v : RingSilentPair.Atom m, k.val ≠ x → m.toMoleculeGraph.Adj k v → Equiv.swap cert.left cert.right v = v := by
  obtain ⟨cert,_⟩ := Option.isSome_iff_exists.mp (c.twins x hx)
  exact ⟨cert,cert.swap_symmetry.2,fun _ _ => cert.other_ligands_fixed⟩

end TetraStereo.Engine.RingCycloalkylPendant
assert_kernel_only TetraStereo.Engine.RingCycloalkylPendant.check?
assert_kernel_only TetraStereo.Engine.RingCycloalkylPendant.Certificate.graph_exchange
assert_kernel_only TetraStereo.Engine.RingCycloalkylPendant.Certificate.tip_hand
assert_kernel_only TetraStereo.Engine.RingCycloalkylPendant.Certificate.methylene_exchange
