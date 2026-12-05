import CyclicOximeOffCenter

namespace CyclicOximeOrdinaryProof
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary RingOximeLikePair
open LocalizedGenericMarkedRecalculation (mirror)
open private compile? from TetraStereo.Engine.RingCyclicOxime
open private rows? ordinary? extended? pair? pair_source from TetraStereo.Engine.RingOximeLikePair
open private coreTree? saturatedTreesIn? from TetraStereo.Engine.RingAlkeneAuxiliary
open private side? pairing? from TetraStereo.Engine.RingMonoalkeneReport

private theorem source {m i n f} (hit : compile? m i n rows? = some f) :
    ∃ face plan, plan? m i n face = some plan ∧
      f.requiredRows = plan.main :: plan.entry :: plan.remaining ∧ f.first = face.nearA ∧ f.second = face.nearB := by
  unfold compile? at hit
  iterate 3 obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨face,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rows,admit,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  iterate 2 obtain ⟨⟨_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  iterate 7 obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  obtain ⟨p,plan,out⟩ := Option.bind_eq_some_iff.mp admit
  cases out
  exact ⟨_,_,plan,rfl,rfl,rfl⟩

/-- The complete raw tree chooses the same imine arm on each mirror. Its
signed Rule 4b result and the measured side of the oxygen reconstruct the
public E/Z. The atom hand comes from its own oxygen-dependent ranking. -/
def Molecular (m : RawMolecule) (cfg : SpatialConfiguration) (i n : Nat)
    (reported : RingOximeLikePair.Report) (ez : DoubleBondStereo) : Prop :=
  let g := fun j => cfg.positions[j]?
  ∃ f face plan tree pair a b x y cis, compile? m i n rows? = some f ∧
    plan? m i n face = some plan ∧ f.first = face.nearA ∧ f.second = face.nearB ∧
    LocalizedGenericMarkedRecalculation.readback? g plan.main = some a ∧
    LocalizedGenericMarkedRecalculation.readback? g plan.entry = some b ∧
    (∀ row ∈ plan.remaining, (LocalizedGenericMarkedRecalculation.readback? g row).isSome) ∧
    coreTree? m i [(i,n)] = some tree ∧
    (∀ chosen, chosen.Sublist [(i,n)] → saturatedTreesIn? m i f.first f.second
      (RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins chosen) tree) = some pair) ∧
    RingAlkeneDonors.compareTrees? (m.atomCount+2) pair.left pair.right g = some (decision a b) ∧
    RingAlkeneDonors.compareTrees? (m.atomCount+2) pair.left pair.right (mirror g) = some (decision a b) ∧
    side? g i n f.first f.oxygen = some x ∧ side? g i n f.second f.oxygen = some y ∧
    pairing? x (-x) y (-y) = some cis ∧ ez = (if (a == b) == cis then .Z else .E) ∧
    reported.center = f.center ∧
    RingDonorGeometry.stableHand? m g 0 (if cis then f.orders.besideFirst else f.orders.besideSecond) = some reported.atom

private theorem ordinary_sound {m cfg i n r ez} (ok : ordinary? m cfg i n = some r)
    (bond : r.bond = .alkene ez) : Molecular m cfg i n r ez := by
  unfold ordinary? at ok
  obtain ⟨f,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨face,plan,admit,required,first,second⟩ := source hit
  rw [required] at ok
  obtain ⟨a,main,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,entry,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,far,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,hy,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨cis,side,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨atom,ha,out⟩ := Option.bind_eq_some_iff.mp ok
  cases out
  obtain ⟨tree,pair,root,views,checked⟩ := plan_sound admit
  have hm := (RingDonorGeometry.stableHand_iff.mp main).2.1
  have ready : ∀ row ∈ plan.remaining, (LocalizedGenericMarkedRecalculation.readback? (fun j => cfg.positions[j]?) row).isSome := by
    apply List.all_eq_true.mp
    unfold guard at far
    split at far
    · assumption
    · contradiction
  exact ⟨_,_,_,_,_,_,_,_,_,_,hit,admit,first,second,hm,entry,ready,root,first ▸ second ▸ views,comparison checked _ hm entry ready,
    reflection checked _ hm entry ready,hx,hy,side,(StereoOutcome.alkene.inj bond).symm,rfl,ha⟩

/-- A common tree pair or a certified reading over all local closure choices. -/
def Compared (m : RawMolecule) (i n first second : Nat) (g : LocalizedGenericMarkedRecalculation.Geometry)
    (a b : RingRetainedStereoDecision.Result) : Prop :=
  (∃ tree p, coreTree? m i [(i,n)] = some tree ∧
    (∀ chosen, chosen.Sublist [(i,n)] → saturatedTreesIn? m i first second
      (RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins chosen) tree) = some p) ∧
    RingAlkeneDonors.compareTrees? (m.atomCount+2) p.left p.right g = some a ∧
    RingAlkeneDonors.compareTrees? (m.atomCount+2) p.left p.right (mirror g) = some b) ∨
  RingOximeClosureChoices.raw? m i n first second g = some (a,b)

private theorem readings_source {m i n first second g a b} (ok : readings? m i n first second g = some (a,b)) :
    Compared m i n first second g a b := by
  unfold readings? at ok
  cases h : pair? m i n first second with
  | none => exact Or.inr (by simpa [h] using ok)
  | some p =>
    rw [h] at ok
    obtain ⟨_,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,hb,out⟩ := Option.bind_eq_some_iff.mp ok
    cases out
    obtain ⟨tree,root,views⟩ := pair_source h
    exact Or.inl ⟨tree,p,root,views,ha,hb⟩

/-- Molecular evidence for a geometry-specific decision with dependent donors. -/
def Measured (m : RawMolecule) (cfg : SpatialConfiguration) (i n : Nat) (r : RingOximeLikePair.Report) : Prop :=
    ∃ f a b x y cis, compile? m i n (fun _ _ _ _ => some []) = some f ∧
      (let g := fun j => cfg.positions[j]?
       Compared m i n f.first f.second g a b ∧
       side? g i n f.first f.oxygen = some x ∧ side? g i n f.second f.oxygen = some y ∧
       pairing? x (-x) y (-y) = some cis ∧ r.center = f.center ∧
       measuredBond? a b cis = some r.bond ∧
       RingDonorGeometry.stableHand? m g 0 (if cis then f.orders.besideFirst else f.orders.besideSecond) = some r.atom)

theorem measured_source {m cfg i n r} (ok : measured? m cfg i n = some r) : Measured m cfg i n r := by
  unfold measured? at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨f,frame,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨a,b⟩,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,hy,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨cis,side,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bond,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,atom,out⟩ := Option.bind_eq_some_iff.mp ok
  cases out
  exact ⟨f,a,b,x,y,cis,frame,readings_source read,hx,hy,side,rfl,bond,atom⟩

private theorem extended_ordinary {m cfg i n r ez} (ok : extended? m cfg i n = some r)
    (bond : r.bond = .alkene ez) : Molecular m cfg i n r ez ∨ Measured m cfg i n r := by
  cases h : ordinary? m cfg i n with
  | some v =>
    obtain rfl : v = r := by simpa [extended?,h] using ok
    exact Or.inl (ordinary_sound h bond)
  | none => exact Or.inr (measured_source (by simpa [extended?,h] using ok))

theorem public_ordinary {m cfg i j r ez} (reported : ringCyclicOximeConfiguration? m cfg i j = some r)
    (bond : r.bond = .alkene ez) :
    (Molecular m cfg i j r ez ∨ Measured m cfg i j r) ∨ (Molecular m cfg j i r ez ∨ Measured m cfg j i r) := by
  cases fr : RingCyclicOxime.frame? m i j with
  | some f =>
    cases got : f.read? m cfg with
    | none => simp [ringCyclicOximeConfiguration?,RingOximeLikePair.fromRaw?,fr,got] at reported
    | some z =>
      have eq : (⟨z.center,.enantiomorphicDoubleBond z.bond,z.atom⟩ : RingOximeLikePair.Report) = r := by
        simpa [ringCyclicOximeConfiguration?,RingOximeLikePair.fromRaw?,fr,got] using reported
      cases eq
      contradiction
  | none =>
    by_cases rev : m.atomZAt i == 7
    · exact Or.inr (extended_ordinary (by simpa [ringCyclicOximeConfiguration?,RingOximeLikePair.fromRaw?,fr,rev] using reported) bond)
    · exact Or.inl (extended_ordinary (by simpa [ringCyclicOximeConfiguration?,RingOximeLikePair.fromRaw?,fr,rev] using reported) bond)

private theorem extended_sequence {m cfg i n r label} (ok : extended? m cfg i n = some r)
    (kind : r.bond = .enantiomorphicDoubleBond label) : Measured m cfg i n r := by
  cases h : ordinary? m cfg i n with
  | none => exact measured_source (by simpa [extended?,h] using ok)
  | some v =>
    obtain rfl : v = r := by simpa [extended?,h] using ok
    unfold ordinary? at h
    obtain ⟨_,hit,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,_,required,_,_⟩ := source hit
    rw [required] at h
    iterate 7 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    contradiction

/-- A sequence descriptor without a legacy Rule 5 frame is witnessed by the
two full molecular comparisons and an independently ranked main methine. -/
theorem public_measured_sequence {m cfg i j r label}
    (outside : RingCyclicOxime.frame? m i j = none)
    (reported : ringCyclicOximeConfiguration? m cfg i j = some r)
    (kind : r.bond = .enantiomorphicDoubleBond label) : Measured m cfg i j r ∨ Measured m cfg j i r := by
  by_cases rev : m.atomZAt i == 7
  · exact Or.inr (extended_sequence (by simpa [ringCyclicOximeConfiguration?,RingOximeLikePair.fromRaw?,outside,rev] using reported) kind)
  · exact Or.inl (extended_sequence (by simpa [ringCyclicOximeConfiguration?,RingOximeLikePair.fromRaw?,outside,rev] using reported) kind)

end CyclicOximeOrdinaryProof
assert_kernel_only CyclicOximeOrdinaryProof.public_ordinary
assert_kernel_only CyclicOximeOrdinaryProof.measured_source
assert_kernel_only CyclicOximeOrdinaryProof.public_measured_sequence
