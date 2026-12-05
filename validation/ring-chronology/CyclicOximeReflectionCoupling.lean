import CyclicOximeAtomOrder

namespace CyclicOximeReflectionCoupling
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCyclicOxime RingMonoalkeneReport.Exocyclic
open CyclicOximeStemPrediction CyclicOximeAtomOrder
open private atomOrder? from TetraStereo.Engine.RingCyclicOxime
open private trace? faceSkeleton? alkylShape? from TetraStereo.Engine.RingMonoalkeneReport
open private orientation? closer? routeRank? frame_routes final_read stemTip RouteRank.agrees from CyclicOximeStemPrediction

private def direction? (m : RawMolecule) (c n : Nat) (s : RingFace) :
    Option (PLift (orientation? m c s = some true)) := do
  let seg ← (trace? m m.atomCount c s.nearA).attach
  let result ← CyclicOximeCircuitReader.fromBonds? m c n false
  if ok : result.val.donor = s.center ∧ result.val.path = seg.val.1.reverse ++ [c] ∧
      result.val.incoming = s.nearA ∧ result.val.outgoing = s.nearB then
    return ⟨by
      have greater := result.property
      rw [ok.1,ok.2.1,ok.2.2.1,ok.2.2.2] at greater
      exact Option.bind_eq_some_iff.mpr ⟨_,seg.property,by simp [closer?,greater,guard]⟩⟩
  else none

private theorem positions {s : RingFace} {cmp ids}
    (nd : [s.armA,s.armB,s.alkyl,s.hydrogen].Nodup) (hit : answer s cmp true = some ids) :
    ids.erase s.alkyl = [s.armA,s.armB,s.hydrogen] ∧ ids.idxOf s.alkyl % 2 = 0 := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have pa := nd.1.2.1
  have pb := nd.2.1.1
  cases cmp <;> cases hit <;> simp [pa,pb,List.idxOf_cons_ne _ pa,List.idxOf_cons_ne _ pb]

/-- In an assigned frame the two possible pendant positions are both
even. For the descriptor-pair prediction it is unnecessary to evaluate
which position wins. The two auxiliary projections still require evidence. -/
def certify? (m : RawMolecule) (i j : Nat) :
    Option {r : Prediction // rawCoupling? m i j = some ⟨r.same,r.same⟩} := do
  let frame ← (frame? m i j).attach
  let f := frame.val
  let sk ← (faceSkeleton? m f.carbon f.nitrogen).attach
  let s := sk.val.1
  let k := sk.val.2
  let shape ← alkylShape? m m.atomCount [s.center] s.center s.alkyl
  let (t,tip) := stemTip shape
  let left ← routeRank? m f f.first t k tip s.alkyl s.armA s.armB s.hydrogen
  let right ← routeRank? m f f.second t k tip s.alkyl s.armB s.armA s.hydrogen
  let orientation ← direction? m f.carbon f.nitrogen s
  let law ← law? m f.carbon f.nitrogen s
  return ⟨⟨t,k,tip⟩,by
    have reads := frame_routes frame.property
    have actual := final_read reads.2 sk.property orientation.down
    obtain ⟨cmp,_,both⟩ := law.down.2
    have pos := positions law.down.1 ((both true).symm.trans actual)
    have nd := (List.perm_middle (a := s.alkyl) (l₁ := [s.armA,s.armB]) (l₂ := [s.hydrogen])).nodup_iff.mp law.down.1
    have pair := CyclicOximePendantParity.oriented_pair tip true frame.property nd
      (RouteRank.agrees left.down _ reads.1.1) (RouteRank.agrees right.down _ reads.1.2) pos.1 pos.2
    simpa [Prediction.same] using pair⟩

theorem every_geometry {m i j r} (checked : (certify? m i j).map Subtype.val = some r)
    {cfg report} (hit : fromRaw? m cfg i j = some report) :
    (report.bond = .seqCis ↔ report.atom = .R) ↔ r.pendantMethylenes < r.ringMethylenes := by
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp checked
  simpa [Prediction.same] using CyclicOximeCorrelation.all_geometries w.property hit

end CyclicOximeReflectionCoupling
assert_kernel_only CyclicOximeReflectionCoupling.every_geometry
