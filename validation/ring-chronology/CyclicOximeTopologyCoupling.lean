import CyclicOximeReflectionCoupling
import CyclicOximeTopologyOrder

namespace CyclicOximeTopologyCoupling
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCyclicOxime RingMonoalkeneReport.Exocyclic
open CyclicOximeStemPrediction CyclicOximeAtomOrder
open private atomOrder? from TetraStereo.Engine.RingCyclicOxime
open private trace? faceSkeleton? alkylShape? from TetraStereo.Engine.RingMonoalkeneReport
open private routeOrder? frame_routes final_read stemTip from CyclicOximeStemPrediction

open private direction? positions from CyclicOximeReflectionCoupling

private def route? (m : RawMolecule) (f : RingCyclicOxime.Frame) (near t k : Nat)
    (tip : CyclicOximeSparseStem.Tip) (p a b h : Nat) :
    Option (PLift (routeOrder? m f near = some (CyclicOximeAuxiliaryRanks.ranked tip t k p a b h))) := do
  let seg ← (trace? m m.atomCount f.carbon near).attach
  let proof ← CyclicOximeTopologyOrder.certify? m f.carbon f.nitrogen (seg.val.1 ++ [f.center]) tip t k p a b h
  return ⟨Option.bind_eq_some_iff.mpr ⟨_,seg.property,proof.down⟩⟩

/-- Predict the descriptor coupling from the projected branch topology in
both directions, the raw return circuit and the molecular arm exchange. -/
def certify? (m : RawMolecule) (i j : Nat) :
    Option {r : Prediction // rawCoupling? m i j = some ⟨r.same,r.same⟩} := do
  let frame ← (frame? m i j).attach
  let f := frame.val
  let sk ← (faceSkeleton? m f.carbon f.nitrogen).attach
  let s := sk.val.1
  let k := sk.val.2
  let shape ← alkylShape? m m.atomCount [s.center] s.center s.alkyl
  let (t,tip) := stemTip shape
  let left ← route? m f f.first t k tip s.alkyl s.armA s.armB s.hydrogen
  let right ← route? m f f.second t k tip s.alkyl s.armB s.armA s.hydrogen
  let orientation ← direction? m f.carbon f.nitrogen s
  let law ← law? m f.carbon f.nitrogen s
  return ⟨⟨t,k,tip⟩,by
    have reads := frame_routes frame.property
    have actual := final_read reads.2 sk.property orientation.down
    obtain ⟨cmp,_,both⟩ := law.down.2
    have pos := positions law.down.1 ((both true).symm.trans actual)
    have nd := (List.perm_middle (a := s.alkyl) (l₁ := [s.armA,s.armB]) (l₂ := [s.hydrogen])).nodup_iff.mp law.down.1
    have pair := CyclicOximePendantParity.oriented_pair tip true frame.property nd
      (Option.some.inj (reads.1.1.symm.trans left.down)) (Option.some.inj (reads.1.2.symm.trans right.down)) pos.1 pos.2
    simpa [Prediction.same] using pair⟩

theorem every_geometry {m i j r} (checked : (certify? m i j).map Subtype.val = some r)
    {cfg report} (hit : fromRaw? m cfg i j = some report) :
    (report.bond = .seqCis ↔ report.atom = .R) ↔ r.pendantMethylenes < r.ringMethylenes := by
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp checked
  simpa [Prediction.same] using CyclicOximeCorrelation.all_geometries w.property hit

end CyclicOximeTopologyCoupling
assert_kernel_only CyclicOximeTopologyCoupling.every_geometry
