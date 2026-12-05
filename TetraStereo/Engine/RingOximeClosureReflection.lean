import TetraStereo.Engine.RingOximeClosureCompile

/-! Reflection covariance of the full multi-orbit joint oxime reader. -/
namespace TetraStereo.Engine.RingOximeClosureReflection
open OneCenter RawMolecule
open LocalizedGenericMarkedRecalculation (Geometry mirror readback? readback_mirror)
open RingOximeClosureChoices (Reading)
open RingOximeLikePair (Report measuredBond?)
open RingDonorGeometry (DonorFrame donorFrame? stableHand? faces probe)
open RingMonoalkeneReport.Exocyclic (reflectBondOutcome)
open private side? pairing? side_mirror from TetraStereo.Engine.RingMonoalkeneReport
open private compile? from TetraStereo.Engine.RingCyclicOxime

private theorem mirror_twice (g : Geometry) : mirror (mirror g) = g := by
  funext i
  cases h : g i with
  | none => simp [mirror,h]
  | some v => cases v; simp [mirror,h,CartesianPoint3.reflectX]

/-- Success transported through an input involution also transports failure. -/
private theorem lift_involution {X Y : Type} {f : X → Option Y} {s : X → X} {t : Y → Y}
    (inv : Function.Involutive s)
    (move : ∀ x y, f x = some y → f (s x) = some (t y)) (x : X) :
    f (s x) = (f x).map t := by
  cases h : f x with
  | some y => exact move x y h
  | none =>
    cases k : f (s x) with
    | none => rfl
    | some y =>
      have back := move (s x) y k
      rw [inv x,h] at back
      contradiction

private def reflectFrame (f : DonorFrame) : DonorFrame :=
  ⟨f.center.reflectX,f.donor0.reflectX,f.donor1.reflectX,f.donor2.reflectX,f.donor3.reflectX⟩

private theorem frame_move {m g atoms f} (h : donorFrame? m g atoms = some f) :
    donorFrame? m (mirror g) atoms = some (reflectFrame f) := by
  rcases atoms with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩⟩ <;> try contradiction
  simp only [donorFrame?] at h ⊢
  split at h <;> try contradiction
  rename_i center eqn
  obtain ⟨pc,hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pa,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pb,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pd,hd,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pe,he,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  simp [mirror,hc,ha,hb,hd,he,reflectFrame]

open RedBookIR9.FourCoordinateSpatialPerception (Frame)
open private neg_face from TetraStereo.Engine.RingDonorGeometry

private theorem faces_mirror (f : DonorFrame) {tol : ℚ} (pos : 0 ≤ tol) (i : Fin 4) :
    faces (reflectFrame f) tol i = (faces f tol i).map RS.swap := by
  have vol : (reflectFrame f).centerVolumeAt i = -f.centerVolumeAt i := by
    fin_cases i <;> apply CartesianPoint3.orientedVolume_reflectX
  exact (congrArg (RingDonorGeometry.faceHand tol) vol).trans (neg_face pos _)

theorem stable_mirror (m : RawMolecule) (g : Geometry) (tol : ℚ) (atoms : List Nat) :
    stableHand? m (mirror g) tol atoms = (stableHand? m g tol atoms).map RS.swap := by
  apply lift_involution (f := fun geom => stableHand? m geom tol atoms) mirror_twice
  intro geom h yes
  obtain ⟨pos,hand,f,frame,all⟩ := RingDonorGeometry.stableHand_iff.mp yes
  refine RingDonorGeometry.stableHand_iff.mpr ⟨pos,by simp [readback_mirror,hand],_,frame_move frame,?_⟩
  intro i j diff
  have base := all i j diff
  unfold probe at base ⊢
  rw [faces_mirror f pos,faces_mirror f pos]
  cases a : faces f tol i <;> cases b : faces f tol j <;> simp_all

private theorem view_move {m i l r g v pol k}
    (hit : RingOximeClosureOrbits.readView? m i l r g v pol = some k) :
    RingOximeClosureOrbits.readView? m i l r (mirror g) v pol = some k.swap := by
  unfold RingOximeClosureOrbits.readView? at hit ⊢
  obtain ⟨left,hl,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨right,hr,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨a,ha,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨b,hb,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact Option.bind_eq_some_iff.mpr ⟨left,hl,Option.bind_eq_some_iff.mpr ⟨right,hr,
    Option.bind_eq_some_iff.mpr ⟨b,hb,Option.bind_eq_some_iff.mpr ⟨a,by simpa only [mirror_twice] using ha,rfl⟩⟩⟩⟩

private theorem policy_move {m i n l r g pol k}
    (hit : RingOximeClosureOrbits.readRaw? m i n l r g pol = some k) :
    RingOximeClosureOrbits.readRaw? m i n l r (mirror g) pol = some k.swap := by
  unfold RingOximeClosureOrbits.readRaw? at hit ⊢
  iterate 5
    obtain ⟨val,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
    apply Option.bind_eq_some_iff.mpr
    refine ⟨val,ok,?_⟩
  apply (RingCoreCopies.projectionConsensus_iff ..).mpr
  intro chosen sub
  exact view_move ((RingCoreCopies.projectionConsensus_iff ..).mp hit chosen sub)

theorem raw_mirror (m : RawMolecule) (i n l r : Nat) (g : Geometry) :
    RingOximeClosureClasses.raw? m i n l r (mirror g) =
      (RingOximeClosureClasses.raw? m i n l r g).map Prod.swap := by
  apply lift_involution mirror_twice
  intro geom k hit
  obtain ⟨part,shape,all⟩ := RingOximeClosureClasses.raw_iff.mp hit
  exact RingOximeClosureClasses.raw_iff.mpr ⟨part,shape,fun pol h => policy_move (all pol h)⟩

private theorem bond_move {a b : RingRetainedStereoDecision.Result} {cis bond}
    (hit : measuredBond? a b cis = some bond) :
    measuredBond? b a cis = some (reflectBondOutcome bond) := by
  unfold measuredBond? at hit
  obtain ⟨_,nonzero,hit⟩ := Option.bind_eq_some_iff.mp hit
  have nz : a.score ≠ 0 := by simpa [guard] using nonzero
  split at hit
  · rename_i ha hb
    obtain ⟨_,equal,out⟩ := Option.bind_eq_some_iff.mp hit
    have eqn : a.score = b.score := by simpa [guard] using equal
    cases out
    cases cis <;> by_cases pos : 0 < a.score <;> simp [measuredBond?,ha,hb,← eqn,nz,pos,reflectBondOutcome]
  · rename_i ha hb
    obtain ⟨_,equal,out⟩ := Option.bind_eq_some_iff.mp hit
    have eqn : b.score = -a.score := by simpa [guard] using equal
    cases out
    rcases lt_or_gt_of_ne nz with neg | pos
    · cases cis <;> simp [measuredBond?,ha,hb,eqn,nz,neg,not_lt_of_ge neg.le,reflectBondOutcome]
    · cases cis <;> simp [measuredBond?,ha,hb,eqn,nz,pos,not_lt_of_ge pos.le,reflectBondOutcome]
  · contradiction

def reflectReport (r : Report) : Report := ⟨r.center,reflectBondOutcome r.bond,r.atom.swap⟩

def reflected (cfg : SpatialConfiguration) : SpatialConfiguration := ⟨cfg.positions.map CartesianPoint3.reflectX⟩

private theorem reflected_twice : Function.Involutive reflected := by
  rintro ⟨xs⟩
  have twice (a : CartesianPoint3) : a.reflectX.reflectX = a := by cases a; simp [CartesianPoint3.reflectX]
  simp [reflected,List.map_map,Function.comp_def,twice]

private theorem report_move {m cfg u v out} (hit : RingOximeClosureClasses.configuration? m cfg u v = some out) :
    RingOximeClosureClasses.configuration? m (reflected cfg) u v = some (reflectReport out) := by
  let g : Geometry := fun j => cfg.positions[j]?
  have coords : (fun j => (reflected cfg).positions[j]?) = mirror g := by
    funext j
    simp [reflected,mirror,g]
  unfold RingOximeClosureClasses.configuration? at hit ⊢
  have lenEq : (reflected cfg).positions.length = cfg.positions.length := List.length_map _
  simp only [lenEq]
  obtain ⟨_,len,hit⟩ := Option.bind_eq_some_iff.mp hit
  apply Option.bind_eq_some_iff.mpr
  refine ⟨_,len,?_⟩
  split at hit
  rename_i i n endpoints
  rw [endpoints]
  obtain ⟨f,hf,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨a,b⟩,hp,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,hx,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,hy,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨cis,hc,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨bond,hb,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨atom,ht,out⟩ := Option.bind_eq_some_iff.mp hit
  cases out
  apply Option.bind_eq_some_iff.mpr
  refine ⟨f,hf,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨(b,a),by rw [coords,raw_mirror]; change (RingOximeClosureClasses.raw? m i n f.first f.second g).map Prod.swap = some (b,a); rw [hp]; rfl,
    Option.bind_eq_some_iff.mpr ⟨x,by rw [coords,side_mirror]; exact hx,Option.bind_eq_some_iff.mpr ⟨y,by rw [coords,side_mirror]; exact hy,Option.bind_eq_some_iff.mpr ⟨cis,hc,
    Option.bind_eq_some_iff.mpr ⟨_,bond_move hb,Option.bind_eq_some_iff.mpr ⟨atom.swap,by rw [coords,stable_mirror,ht]; rfl,rfl⟩⟩⟩⟩⟩⟩

theorem configuration_mirror (m : RawMolecule) (cfg : SpatialConfiguration) (u v : Nat) :
    RingOximeClosureCompile.configuration? m (reflected cfg) u v =
      (RingOximeClosureCompile.configuration? m cfg u v).map reflectReport := by
  simp only [RingOximeClosureCompile.configuration_eq]
  exact lift_involution (f := fun c => RingOximeClosureClasses.configuration? m c u v) reflected_twice (fun _ _ hit => report_move hit) cfg

theorem prepared_mirror {m u v read} (hit : RingOximeClosureCompile.prepare? m u v = some read)
    (cfg : SpatialConfiguration) : read (reflected cfg) = (read cfg).map reflectReport := by
  simpa [RingOximeClosureCompile.configuration?,hit] using configuration_mirror m cfg u v

/-- Both joint reports can be obtained with one evaluation of the prepared reader. -/
def mirrorPair? (read : SpatialConfiguration → Option Report) (cfg : SpatialConfiguration) :
    Option (Report × Report) := (read cfg).map fun r => (r,reflectReport r)

theorem mirrorPair_eq {m u v read} (hit : RingOximeClosureCompile.prepare? m u v = some read)
    (cfg : SpatialConfiguration) :
    mirrorPair? read cfg = (do let a ← read cfg; let b ← read (reflected cfg); pure (a,b)) := by
  rw [prepared_mirror hit]
  cases h : read cfg <;> simp [mirrorPair?,h]

/-- The reported atom always changes hand, so refusal is the only fixed output. -/
theorem mirror_equal_iff {m u v read} (hit : RingOximeClosureCompile.prepare? m u v = some read)
    (cfg : SpatialConfiguration) : read (reflected cfg) = read cfg ↔ read cfg = none := by
  rw [prepared_mirror hit]
  cases h : read cfg with
  | none => simp
  | some r =>
    have diff : reflectReport r ≠ r := by
      intro same
      have hand : r.atom.swap = r.atom := congrArg Report.atom same
      cases e : r.atom <;> simp [e,RS.swap] at hand
    simp [diff]

end TetraStereo.Engine.RingOximeClosureReflection
assert_kernel_only TetraStereo.Engine.RingOximeClosureReflection.stable_mirror
assert_kernel_only TetraStereo.Engine.RingOximeClosureReflection.raw_mirror
assert_kernel_only TetraStereo.Engine.RingOximeClosureReflection.configuration_mirror
assert_kernel_only TetraStereo.Engine.RingOximeClosureReflection.prepared_mirror
assert_kernel_only TetraStereo.Engine.RingOximeClosureReflection.mirrorPair_eq
assert_kernel_only TetraStereo.Engine.RingOximeClosureReflection.mirror_equal_iff
