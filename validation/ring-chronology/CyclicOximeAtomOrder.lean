import RingAtomOrderLaw
import RingLigandReflection

namespace CyclicOximeAtomOrder
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingMonoalkeneReport.Exocyclic
open RingLigandExchange RingLigandReflection
open private atomOrder? from TetraStereo.Engine.RingCyclicOxime
open private faceSkeleton? from TetraStereo.Engine.RingMonoalkeneReport
open private first_wins from TetraStereo.Examples.CumuleneRingEndRank

def pendantComparison? (m : RawMolecule) (f : RingFace) : Option Ordering := do
  let arm ← RingMonoalkeneReport.key? m f.center f.armA
  let side ← RingMonoalkeneReport.key? m f.center f.alkyl
  return compareCanonicalBranchKeys arm side

def answer (f : RingFace) (cmp : Ordering) (face : Bool) :=
  RingAtomOrderLaw.predicted cmp (if face then f.armA else f.armB)
    (if face then f.armB else f.armA) f.alkyl f.hydrogen

/-- All four keys exist on an admitted valence-correct graph with total
isolated-axis labels. The physical arm exchange and the head elements
reduce both production atom orders to one arm-versus-pendant comparison. -/
theorem raw {m f σ} (ex : Exchange m σ) (ok : m.StereochemicalAdmissible) (val : m.ValenceOK)
    (iso : m.localizedMancudeEdges = []) (bound : f.center < m.atomCount)
    (fixed : σ f.center = f.center) (moves : σ f.armA = f.armB)
    (ns : (m.writtenNeighbors f.center).Perm [f.armA,f.armB,f.alkyl,f.hydrogen])
    (nd : [f.armA,f.armB,f.alkyl,f.hydrogen].Nodup)
    (bonds : ∀ v ∈ m.writtenNeighbors f.center, 0 < m.bondOrder f.center v)
    (z : [f.armA,f.alkyl,f.hydrogen].map m.atomZAt = [6,6,1]) :
    ∃ cmp, pendantComparison? m f = some cmp ∧ ∀ face, atomOrder? m f face = answer f cmp face := by
  obtain ⟨fallback,_,_⟩ := RingAtomOrderLaw.ligand ok val iso bound (bonds f.hydrogen (ns.mem_iff.mpr (by simp)))
  let key := fun v => (RingMonoalkeneReport.key? m f.center v).getD fallback
  have read (a : Nat) (mem : a ∈ m.writtenNeighbors f.center) :
      RingMonoalkeneReport.key? m f.center a = some (key a) ∧
      ∃ rest, (key a).rule1a = [([],⟨m.atomZAt a,1⟩)] :: rest := by
    obtain ⟨k,h,rs⟩ := RingAtomOrderLaw.ligand ok val iso bound (bonds a mem)
    simpa [key,h] using rs
  have a := read f.armA (ns.mem_iff.mpr (by simp))
  have b := read f.armB (ns.mem_iff.mpr (by simp))
  have p := read f.alkyl (ns.mem_iff.mpr (by simp))
  have h := read f.hydrogen (ns.mem_iff.mpr (by simp))
  have tie := RingLigandExchange.compiled ex iso f.center f.armA a.1 (fixed ▸ moves ▸ b.1)
  rw [moves] at tie
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at z
  have ah := first_wins _ _ _ _ (show m.atomZAt f.hydrogen < m.atomZAt f.armA by omega) a.2 h.2
  have ph := first_wins _ _ _ _ (show m.atomZAt f.hydrogen < m.atomZAt f.alkyl by omega) p.2 h.2
  exact ⟨_,by simp [pendantComparison?,a.1,p.1],fun face =>
    RingAtomOrderLaw.final_order face key (fun v hv => (read v hv).1) ns nd tie ah ph⟩

/-- The raw hypotheses prove the classification for both faces without
running a full key comparison, including the pendant comparison. -/
def law? (m : RawMolecule) (i n : Nat) (f : RingFace) :
    Option (PLift ([f.armA,f.armB,f.alkyl,f.hydrogen].Nodup ∧ ∃ cmp,
      pendantComparison? m f = some cmp ∧ ∀ face, atomOrder? m f face = answer f cmp face)) := do
  let pairs ← pairs? m i n f
  let ex ← certify? m pairs
  let σ := exchange pairs
  let ns := m.writtenNeighbors f.center
  if localOk : m.stereochemicalAdmissible? = true ∧ m.valenceOK? = true ∧
      f.center < m.atomCount ∧ σ f.center = f.center ∧ σ f.armA = f.armB ∧
      ns.Perm [f.armA,f.armB,f.alkyl,f.hydrogen] ∧ [f.armA,f.armB,f.alkyl,f.hydrogen].Nodup ∧
      (∀ v ∈ ns, 0 < m.bondOrder f.center v) ∧ [f.armA,f.alkyl,f.hydrogen].map m.atomZAt = [6,6,1] then
    if topo : (m.atoms.all (fun a => a.charge == 0)) = true ∧
        (m.bonds.all fun b => decide (b.kind = .single ∨ (b.source = i ∧ b.target = n) ∨
          (b.source = n ∧ b.target = i))) = true then
      have isolated := CyclicOximeKeyTotal.isolated i n (m.stereochemicalAdmissible?_eq_true_iff.mp localOk.1).1.1
        (fun id a hit => beq_iff_eq.mp (List.all_eq_true.mp topo.1 a (listGet?_eq_some_implies_mem _ id _ hit)))
        (fun b hb => of_decide_eq_true (List.all_eq_true.mp topo.2 b hb))
      have law := raw ex.down (m.stereochemicalAdmissible?_eq_true_iff.mp localOk.1)
        (m.valenceOK?_eq_true_iff.mp localOk.2.1) isolated localOk.2.2.1 localOk.2.2.2.1 localOk.2.2.2.2.1
        localOk.2.2.2.2.2.1 localOk.2.2.2.2.2.2.1 localOk.2.2.2.2.2.2.2.1 localOk.2.2.2.2.2.2.2.2
      return ⟨localOk.2.2.2.2.2.2.1,law⟩
    else none
  else none

/-- Read the one remaining comparison when the actual ranks are required. -/
def inspect? (m : RawMolecule) (i n : Nat) :
    Option (Σ f : RingFace, {cmp : Ordering // ∀ face, atomOrder? m f face = answer f cmp face}) := do
  let (f,_) ← faceSkeleton? m i n
  let law ← law? m i n f
  let result ← (pendantComparison? m f).attach
  return ⟨f,result.val,by obtain ⟨_,same,both⟩ := law.down.2; exact Option.some.inj (same.symm.trans result.property) ▸ both⟩

end CyclicOximeAtomOrder
assert_kernel_only CyclicOximeAtomOrder.raw
assert_kernel_only CyclicOximeAtomOrder.inspect?
