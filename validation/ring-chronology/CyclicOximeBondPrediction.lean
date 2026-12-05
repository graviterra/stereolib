import CyclicOximeRawAuxiliaryReader
import CyclicOximeReflectionCoupling

namespace CyclicOximeBondPrediction
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCyclicOxime RingAlkeneAuxiliary
open CyclicOximeStemPrediction CyclicOximeAtomOrder CyclicOximeAuxiliaryRanks
open private compile? from TetraStereo.Engine.RingCyclicOxime
open private trace? faceSkeleton? from TetraStereo.Engine.RingMonoalkeneReport
open private routeOrder? frame_routes final_read from CyclicOximeStemPrediction
open private direction? positions from CyclicOximeReflectionCoupling

private theorem frame_sites {m i n f face k} (carbon : m.atomZAt i = 6)
    (built : frame? m i n = some f) (sk : faceSkeleton? m i n = some (face,k)) :
    f.carbon = i ∧ f.nitrogen = n ∧ f.center = face.center ∧ f.first = face.nearA ∧ f.second = face.nearB := by
  simp [frame?,carbon] at built
  unfold compile? at built
  iterate 3 obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
  split at built <;> try contradiction
  obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
  split at built <;> try contradiction
  obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,found,built⟩ := Option.bind_eq_some_iff.mp built
  rw [sk] at found
  cases found
  iterate 2 obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
  iterate 2 obtain ⟨⟨_,_⟩,_,built⟩ := Option.bind_eq_some_iff.mp built
  iterate 7 obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
  cases built
  simp

/-- Build the prediction from written atoms and bonds before asking for a
frame or a geometry. For every accepted frame the descriptor pair follows. -/
def predict? (m : RawMolecule) (i n : Nat) :
    Option {r : Prediction // ∀ f, frame? m i n = some f → rawCoupling? m i n = some ⟨r.same,r.same⟩} := do
  let sk ← (faceSkeleton? m i n).attach
  let s := sk.val.1
  let k := sk.val.2
  let a ← CyclicOximeRawAuxiliaryReader.fromBonds? m i n false
  let b ← CyclicOximeRawAuxiliaryReader.fromBonds? m i n true
  let (t,tip) := (a.val.stem.length,a.val.tip)
  let l ← (trace? m m.atomCount i s.nearA).attach
  let r ← (trace? m m.atomCount i s.nearB).attach
  if ok : m.atomZAt i = 6 ∧ a.val.path = l.val.1 ++ [s.center] ∧ b.val.path = r.val.1 ++ [s.center] ∧
      a.val.order = ranked tip t k s.alkyl s.armA s.armB s.hydrogen ∧
      b.val.order = ranked tip t k s.alkyl s.armB s.armA s.hydrogen then
    let orientation ← direction? m i n s
    let law ← law? m i n s
    return ⟨⟨t,k,tip⟩,by
      intro f admitted
      obtain ⟨fi,fn,fc,fa,fb⟩ := frame_sites ok.1 admitted sk.property
      have reads := frame_routes admitted
      have ske : faceSkeleton? m f.carbon f.nitrogen = some (s,k) := by simpa only [fi,fn] using sk.property
      have actual := final_read reads.2 ske (fi ▸ orientation.down)
      obtain ⟨cmp,_,both⟩ := law.down.2
      have pos := positions law.down.1 ((both true).symm.trans actual)
      have nd := (List.perm_middle (a := s.alkyl) (l₁ := [s.armA,s.armB]) (l₂ := [s.hydrogen])).nodup_iff.mp law.down.1
      have left := a.property.2.2
      have right := b.property.2.2
      rw [ok.2.1,ok.2.2.2.1] at left
      rw [ok.2.2.1,ok.2.2.2.2] at right
      have first := reads.1.1
      have second := reads.1.2
      unfold routeOrder? at first second
      rw [fi,fn,fc,fa] at first
      rw [fi,fn,fc,fb] at second
      have pair := CyclicOximePendantParity.oriented_pair tip true admitted nd
        (Option.some.inj (first.symm.trans (Option.bind_eq_some_iff.mpr ⟨_,l.property,left⟩))) (Option.some.inj (second.symm.trans (Option.bind_eq_some_iff.mpr ⟨_,r.property,right⟩))) pos.1 pos.2
      simpa [Prediction.same] using pair⟩
  else none

theorem every_geometry {m i n r} (raw : (predict? m i n).map Subtype.val = some r)
    {cfg report} (assigned : RingCyclicOxime.fromRaw? m cfg i n = some report) :
    (report.bond = .seqCis ↔ report.atom = .R) ↔ r.pendantMethylenes < r.ringMethylenes := by
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp raw
  obtain ⟨f,frame,_⟩ := Option.bind_eq_some_iff.mp assigned
  simpa [Prediction.same] using CyclicOximeCorrelation.all_geometries (w.property f frame) assigned

end CyclicOximeBondPrediction
assert_kernel_only CyclicOximeBondPrediction.every_geometry
