import CyclicOximePendantParity
import CyclicOximeFinalBlock
import CyclicOximeReturnOrientation

namespace CyclicOximeStemPrediction
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCyclicOxime RingAlkeneAuxiliary
open CyclicOximeOccurrenceStem CyclicOximeSparseStem CyclicOximeTerminalInventory CyclicOximeAuxiliaryRanks
open private atom_sorted from CyclicOximeFaceExchange
open private atom_physical from CyclicOximeCorrelation
open private compile? atomOrder? from TetraStereo.Engine.RingCyclicOxime
open RingMonoalkeneReport.Exocyclic
open private trace? faceSkeleton? alkylShape? from TetraStereo.Engine.RingMonoalkeneReport
open private coreTree? source incidentAt? from TetraStereo.Engine.RingAlkeneAuxiliary

private def routeOrder? (m : RawMolecule) (f : RingCyclicOxime.Frame) (near : Nat) := do
  let (path,_) ← trace? m m.atomCount f.carbon near
  invariantDonorOrder? m f.carbon (path ++ [f.center]) [(f.carbon,f.nitrogen)]

private def Routes (m : RawMolecule) (f : RingCyclicOxime.Frame) :=
  routeOrder? m f f.first = some f.orders.firstAux ∧ routeOrder? m f f.second = some f.orders.secondAux

private def closer? (m : RawMolecule) (carbon : Nat) (s : RingFace) (path : List Nat) : Option Bool := do
  let win ← coreRayComparison? m s.center (path.reverse ++ [carbon]) s.nearA s.nearB [] []
  guard (win != .eq)
  return win == .gt

private def orientation? (m : RawMolecule) (carbon : Nat) (s : RingFace) := do
  let (path,_) ← trace? m m.atomCount carbon s.nearA
  closer? m carbon s path

private def FinalRead (m : RawMolecule) (f : RingCyclicOxime.Frame) :=
  ∃ s k win, faceSkeleton? m f.carbon f.nitrogen = some (s,k) ∧
    orientation? m f.carbon s = some win ∧ atomOrder? m s win = some f.orders.besideFirst

private theorem compile_routes {m i j f} (hit : compile? m i j = some f) : Routes m f ∧ FinalRead m f := by
  unfold compile? at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨s,k⟩,skeleton,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨a,_⟩,ha,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨b,_⟩,hb,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨win,wread,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨u,hu,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,hv,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,finalRead,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp hit
  cases out
  exact ⟨⟨Option.bind_eq_some_iff.mpr ⟨_,ha,hu⟩,Option.bind_eq_some_iff.mpr ⟨_,hb,hv⟩⟩,
    s,k,win,skeleton,Option.bind_eq_some_iff.mpr ⟨_,ha,wread⟩,finalRead⟩

private theorem frame_routes {m i j f} (hit : RingCyclicOxime.frame? m i j = some f) : Routes m f ∧ FinalRead m f := by
  unfold RingCyclicOxime.frame? at hit
  split at hit <;> exact compile_routes hit

private def ray? (m : RawMolecule) (view : Tree) (sides : List Tree) (id n : Nat)
    (zs : List Nat) : Option (Σ key, Ray m n zs key) := do
  let [tree] := sides.filter (fun s => (source s).atom == id) | none
  let tip ← peel? m n tree
  if inv : Inventory m tip.val zs then
    let key ← (key? m (2*m.atomCount+3) 1 view tree).attach
    return ⟨key.val,⟨tree,tip.val,tip.property,inv,⟨_,_,_,key.property⟩⟩⟩
  else none

private instance : DecidableEq DonorRay := fun x y => by
  cases x; cases y
  rw [DonorRay.mk.injEq]
  infer_instance

private structure RouteRank (m : RawMolecule) (f : RingCyclicOxime.Frame)
    (near : Nat) (target : List Nat) : Prop where
  agrees : ∀ ids, routeOrder? m f near = some ids → ids = target

/-- Inspect one projection. Any successful consensus includes that projection,
so the certificate need not repeat the ranking on the other copy policy. -/
private def routeRank? (m : RawMolecule) (f : RingCyclicOxime.Frame) (near t k : Nat) (shape : Tip)
    (p a b h : Nat) : Option (PLift (RouteRank m f near (ranked shape t k p a b h))) := do
  let seg ← (trace? m m.atomCount f.carbon near).attach
  let path := seg.val.1 ++ [f.center]
  let core := [(f.carbon,f.nitrogen)]
  let tree ← (coreTree? m f.carbon core).attach
  let view := RingCoreCopies.project (RingCoreCopies.joins core) (RingCoreCopies.joins []) tree.val
  let sides ← incidentAt? path none view
  let pend ← ray? m view sides p t shape.labels
  let realRay ← ray? m view sides a k [7,7,6]
  let closure ← ray? m view sides b k []
  guard ((source pend.2.tip).provenance == .realAtom &&
    (source realRay.2.tip).atom == f.carbon && (source realRay.2.tip).provenance == .realAtom &&
    (source closure.2.tip).atom == f.carbon && (source closure.2.tip).provenance == .ringDuplicate 0)
  let rays ← (donorRays? m f.carbon path view).attach
  let [hydrogen] := rays.val.filter (fun v => v.atom == h) | none
  if valid : hydrogen.atom = h ∧ hydrogen.key.rule1a = [atom 1] ∧
      rays.val.Perm [physical p pend.1,physical a realRay.1,physical b closure.1,hydrogen] then
    return ⟨⟨by
      intro ids ok
      unfold routeOrder? at ok
      rw [seg.property] at ok
      obtain ⟨built,bt,consensus⟩ := (invariantDonorOrder_iff ..).mp ok
      rw [tree.property] at bt
      cases bt
      have result := projected_rank shape [7,6] pend.2 closure.2 realRay.2 p a b hydrogen valid.2.1
        rays.property valid.2.2 (consensus [] (List.nil_sublist _))
      simpa only [valid.1] using result⟩⟩
  else none

structure Prediction where
  pendantMethylenes : Nat
  ringMethylenes : Nat
  tip : Tip
  deriving DecidableEq, Repr

def Prediction.same (r : Prediction) := decide (r.pendantMethylenes < r.ringMethylenes)

private def stemTip : AlkylShape → Nat × Tip
  | .methyl => (0,.methyl)
  | .methine _ => (0,.methine)
  | .quaternary _ _ => (0,.quaternary)
  | .methylene child => let (t,tip) := stemTip child; (t+1,tip)

private theorem final_read {m f s k aligned} (compiled : FinalRead m f)
    (skeleton : faceSkeleton? m f.carbon f.nitrogen = some (s,k))
    (direction : orientation? m f.carbon s = some aligned) :
    atomOrder? m s aligned = some f.orders.besideFirst := by
  obtain ⟨_,_,_,found,orient,sorted⟩ := compiled
  rw [skeleton] at found
  cases found
  rw [direction] at orient
  cases orient
  exact sorted

private def finalKey (m : RawMolecule) (s : RingFace) (fallback : CanonicalBranchKey) (n : Nat) :=
  (RingMonoalkeneReport.key? m s.center n).getD fallback

private def alignedReturn? (m : RawMolecule) (carbon : Nat) (s : RingFace) (k : Nat) :
    Option (PLift (orientation? m carbon s = some true)) := do
  let seg ← (trace? m m.atomCount carbon s.nearA).attach
  let result ← CyclicOximeReturnOrientation.certifyReturn? m s.center (seg.val.1.reverse ++ [carbon])
    s.nearA s.nearB k
  return ⟨Option.bind_eq_some_iff.mpr ⟨_,seg.property,by simp [closer?,result.down,guard]⟩⟩

private theorem final_positions {m s aligned ids} (read : atomOrder? m s aligned = some ids)
    (fallback : CanonicalBranchKey)
    (neighbors : (m.writtenNeighbors s.center).Perm [s.armA,s.armB,s.alkyl,s.hydrogen])
    (nd : [s.alkyl,s.armA,s.armB,s.hydrogen].Nodup)
    (tie : compareCanonicalBranchKeys (finalKey m s fallback s.armA) (finalKey m s fallback s.armB) = .eq)
    (ah : compareCanonicalBranchKeys (finalKey m s fallback s.armA) (finalKey m s fallback s.hydrogen) = .gt)
    (ph : compareCanonicalBranchKeys (finalKey m s fallback s.alkyl) (finalKey m s fallback s.hydrogen) = .gt)
    :
    ids.erase s.alkyl = (if aligned then [s.armA,s.armB,s.hydrogen] else [s.armB,s.armA,s.hydrogen]) ∧
      ids.idxOf s.alkyl % 2 = 0 := by
  letI := TetraStereo.Examples.CanonicalBranchNaturality.compareCanonicalBranchKeys_transCmp
  have perm := (atom_physical read).trans neighbors
  have sorted := atom_sorted fallback read
  have nd' := (List.perm_middle (a := s.alkyl) (l₁ := [s.armA,s.armB]) (l₂ := [s.hydrogen])).nodup_iff.mpr nd
  have ne := nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at ne
  have pa := Ne.symm ne.1.1
  have pb := Ne.symm ne.1.2.1
  cases aligned with
  | true =>
    rcases CyclicOximeFinalBlock.block nd' perm sorted tie ah ph with rfl|rfl <;>
      simp [pa,pb,List.idxOf_cons_ne _ pa,List.idxOf_cons_ne _ pb]
  | false =>
    have swap := List.Perm.swap s.armB s.armA [s.alkyl,s.hydrogen]
    have bh := (Std.TransCmp.congr_left (c := _) tie).symm.trans ah
    rcases CyclicOximeFinalBlock.block (swap.nodup_iff.mp nd') (perm.trans swap) sorted
      (Std.OrientedCmp.eq_symm tie) bh ph with rfl|rfl <;>
      simp [pa,pb,List.idxOf_cons_ne _ pa,List.idxOf_cons_ne _ pb]

/-- From the raw bonds and nominated imine endpoints, discover the lengths
and physical rays, certify the two auxiliary rankings and inspect the
arm orientation by rerooting the imine comparison at the donor. -/
def certify? (m : RawMolecule) (i j : Nat) :
    Option {r : Prediction // rawCoupling? m i j = some ⟨r.same,r.same⟩} := do
  let frame ← (RingCyclicOxime.frame? m i j).attach
  let f := frame.val
  let sk ← (faceSkeleton? m f.carbon f.nitrogen).attach
  let s := sk.val.1
  let k := sk.val.2
  let shape ← alkylShape? m m.atomCount [s.center] s.center s.alkyl
  let (t,tip) := stemTip shape
  let p := s.alkyl
  let a := s.armA
  let b := s.armB
  let h := s.hydrogen
  let left ← routeRank? m f f.first t k tip p a b h
  let right ← routeRank? m f f.second t k tip p b a h
  let orientation ← alignedReturn? m f.carbon s k
  let fallback ← RingMonoalkeneReport.key? m s.center h
  let key := finalKey m s fallback
  if valid : [p,a,b,h].Nodup ∧ (m.writtenNeighbors s.center).Perm [a,b,p,h] ∧
      compareCanonicalBranchKeys (key a) (key b) = .eq ∧
      compareCanonicalBranchKeys (key a) (key h) = .gt ∧ compareCanonicalBranchKeys (key p) (key h) = .gt then
    let reads := frame_routes frame.property
    let finalRead := final_read reads.2 sk.property orientation.down
    let pos := final_positions finalRead fallback valid.2.1 valid.1 valid.2.2.1
      valid.2.2.2.1 valid.2.2.2.2
    have pair := CyclicOximePendantParity.oriented_pair tip true frame.property valid.1
      (left.down.agrees _ reads.1.1) (right.down.agrees _ reads.1.2) pos.1 pos.2
    return ⟨⟨t,k,tip⟩,by simpa [Prediction.same] using pair⟩
  else none

/-- Every spatial report that assigns on a certified graph obeys the
structural prediction on the measured OH face and on its opposite. -/
theorem every_geometry {m i j prediction}
    (checked : (certify? m i j).map Subtype.val = some prediction)
    {cfg report} (read : RingCyclicOxime.fromRaw? m cfg i j = some report) :
    (report.bond = .seqCis ↔ report.atom = .R) ↔ prediction.pendantMethylenes < prediction.ringMethylenes := by
  obtain ⟨result,_,rfl⟩ := Option.map_eq_some_iff.mp checked
  simpa [Prediction.same] using CyclicOximeCorrelation.all_geometries result.property read

end CyclicOximeStemPrediction
assert_kernel_only CyclicOximeStemPrediction.certify?
assert_kernel_only CyclicOximeStemPrediction.every_geometry
