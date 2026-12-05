import TetraStereo.Engine.RingDonorRoutes
import TetraStereo.OneCenter.IR9FourCoordinateSpatialPerception

/-! Exact scope of three-neighbor tetrahedral readings at ring donor sites. -/
namespace TetraStereo.Engine.RingDonorGeometry
open OneCenter RingDonorRoutes
abbrev DonorFrame := RedBookIR9.FourCoordinateSpatialPerception.Frame
open LocalizedGenericMarkedRecalculation (Geometry readback?)
open CertifiedLocalizedCIPInput (descriptorOfOrientedVolume?)

def faceHand (tol v : ℚ) : Option RS :=
  if v < -tol then some .R else if tol < v then some .S else none

/-- Omit the primary ligand first; if the determinant is within tolerance,
omit a second ligand. Both minors use signs in the same priority frame. -/
def probe (faces : Fin 4 → Option RS) (i j : Fin 4) := (faces i).or (faces j)

def Consistent (faces : Fin 4 → Option RS) (h : RS) : Prop :=
  (∀ i, faces i = none ∨ faces i = some h) ∧
    (∀ i j, faces i = none → faces j = none → i = j)

instance (faces : Fin 4 → Option RS) (h : RS) : Decidable (Consistent faces h) := by
  unfold Consistent; infer_instance

/-- Every informative face must have the desired sign. At most one face
may be unresolved since any two distinct faces can be tried in succession. -/
theorem all_orders_iff (faces : Fin 4 → Option RS) (h : RS) :
    (∀ i j, i ≠ j → probe faces i j = some h) ↔ Consistent faces h := by
  constructor
  · intro all
    constructor
    · intro i
      cases hit : faces i with
      | none => exact Or.inl rfl
      | some v =>
        have other : ∃ j : Fin 4, i ≠ j := by fin_cases i <;> decide
        obtain ⟨j,diff⟩ := other
        exact Or.inr (by simpa [probe,hit] using all i j diff)
    · intro i j x y
      by_contra ne
      simpa [probe,x,y] using all i j ne
  · rintro ⟨same,unique⟩ i j ne
    rcases same i with x | x
    · rcases same j with y | y
      · exact (ne (unique i j x y)).elim
      · simp [probe,x,y]
    · simp [probe,x]

def faces (f : DonorFrame) (tol : ℚ) (i : Fin 4) := faceHand tol (f.centerVolumeAt i)

private theorem reordered_minors (f : DonorFrame) (π : Equiv.Perm (Fin 4)) :
    ((f.reorder π).donorVolume = f.donorVolume ∧
      ∀ i, (f.reorder π).centerVolumeAt i = f.centerVolumeAt (π i)) ∨
    ((f.reorder π).donorVolume = -f.donorVolume ∧
      ∀ i, (f.reorder π).centerVolumeAt i = -f.centerVolumeAt (π i)) := by
  induction π using Equiv.Perm.swap_induction_on' with
  | one => left; simp
  | mul_swap π a b ne ih =>
    rw [← RedBookIR9.FourCoordinateSpatialPerception.Frame.reorder_reorder]
    have vol := (f.reorder π).donorVolume_reorder_swap a b ne
    have minor := (f.reorder π).centerVolumeAt_reorder_swap a b
    rcases ih with ⟨v,r⟩ | ⟨v,r⟩
    · right
      exact ⟨by rw [vol,v],fun i => by rw [minor i ne,r]; rfl⟩
    · left
      exact ⟨by rw [vol,v,neg_neg],fun i => by rw [minor i ne,r,neg_neg]; rfl⟩

private theorem neg_face {tol : ℚ} (pos : 0 ≤ tol) (v : ℚ) :
    faceHand tol (-v) = (faceHand tol v).map RS.swap := by
  unfold faceHand
  split_ifs <;> first | rfl | exfalso; linarith

private theorem frame_order (f : DonorFrame) {tol : ℚ} (pos : 0 ≤ tol) (π : Equiv.Perm (Fin 4)) :
    probe (faces (f.reorder π) tol) 3 2 = descriptorOfOrientedVolume? (f.reorder π).donorVolume ↔
    probe (faces f tol) (π 3) (π 2) = descriptorOfOrientedVolume? f.donorVolume := by
  rcases reordered_minors f π with ⟨v,r⟩ | ⟨v,r⟩
  · simp only [probe,faces,r,v]
  · have negVol : descriptorOfOrientedVolume? (-f.donorVolume) =
        (descriptorOfOrientedVolume? f.donorVolume).map RS.swap := by
      simpa [faceHand,descriptorOfOrientedVolume?] using neg_face (tol := 0) (by decide) f.donorVolume
    simp only [probe,faces,r,v,neg_face pos,negVol]
    generalize faceHand tol (f.centerVolumeAt (π 3)) = x
    generalize faceHand tol (f.centerVolumeAt (π 2)) = y
    generalize descriptorOfOrientedVolume? f.donorVolume = z
    exact (by decide +revert : (x.map RS.swap).or (y.map RS.swap) = z.map RS.swap ↔ x.or y = z)

/-- Necessary and sufficient condition for the center-based reader in every
physical neighbor order to give the four-ligand hand for that order. The
reader tries the first three written rays, then the first, second and fourth
with opposite parity. Threshold equality counts as unresolved. -/
theorem neighbor_orders_iff (f : DonorFrame) {tol : ℚ} (pos : 0 ≤ tol) {h : RS}
    (full : descriptorOfOrientedVolume? f.donorVolume = some h) :
    (∀ π : Equiv.Perm (Fin 4), probe (faces (f.reorder π) tol) 3 2 =
      descriptorOfOrientedVolume? (f.reorder π).donorVolume) ↔ Consistent (faces f tol) h := by
  rw [← all_orders_iff]
  constructor
  · intro orders i j different
    have reachable : ∀ i j : Fin 4, i ≠ j → ∃ π : Equiv.Perm (Fin 4), π 3 = i ∧ π 2 = j := by decide +kernel
    obtain ⟨π,x,y⟩ := reachable _ _ different
    simpa [x,y,full] using (frame_order f pos π).mp (orders π)
  · intro agree π
    rw [frame_order f pos π,full]
    exact agree _ _ (π.injective.ne (by decide : (3 : Fin 4) ≠ 2))

/-- Move only the center to the centroid of the four fixed ligand positions. -/
def centered (f : DonorFrame) : DonorFrame :=
  { f with center := ⟨(f.donor0.x+f.donor1.x+f.donor2.x+f.donor3.x)/4,
    (f.donor0.y+f.donor1.y+f.donor2.y+f.donor3.y)/4,
    (f.donor0.z+f.donor1.z+f.donor2.z+f.donor3.z)/4⟩ }

theorem centroid_minors (f : DonorFrame) (i : Fin 4) :
    (centered f).centerVolumeAt i = f.donorVolume / 4 := by
  fin_cases i <;> dsimp [centered,RedBookIR9.FourCoordinateSpatialPerception.Frame.centerVolumeAt,RedBookIR9.FourCoordinateSpatialPerception.Frame.centerVolume0,RedBookIR9.FourCoordinateSpatialPerception.Frame.centerVolume1,
    RedBookIR9.FourCoordinateSpatialPerception.Frame.centerVolume2,RedBookIR9.FourCoordinateSpatialPerception.Frame.centerVolume3,RedBookIR9.FourCoordinateSpatialPerception.Frame.donorVolume,CartesianPoint3.orientedVolume] <;> ring

/-- Exact acceptance threshold of the two-face algorithm at the centroid,
including the equality, flat and negative-volume cases. -/
theorem centroid_probe (f : DonorFrame) (tol : ℚ) (i j : Fin 4) :
    probe (faces (centered f) tol) i j = faceHand (4*tol) f.donorVolume := by
  have hn : f.donorVolume / 4 < -tol ↔ f.donorVolume < -(4*tol) := by constructor <;> intro h <;> linarith
  have hp : tol < f.donorVolume / 4 ↔ 4*tol < f.donorVolume := by constructor <;> intro h <;> linarith
  simp only [probe,faces,centroid_minors,faceHand,hn,hp]
  generalize (if f.donorVolume < -(4*tol) then some RS.R else if 4*tol < f.donorVolume then some RS.S else none) = value
  cases value <;> rfl

/-- The donor center must be identified by its four physical incidences.
A ring can contain more than one common neighbor of two rays. -/
def donorFrame? (m : RawMolecule) (g : Geometry) : List Nat → Option DonorFrame
  | [a,b,c,d] => do
    let [p] := (m.writtenNeighbors a).filter (fun v => decide ((m.writtenNeighbors v).Perm [a,b,c,d])) | none
    return ⟨← g p,← g a,← g b,← g c,← g d⟩
  | _ => none

def stableHand? (m : RawMolecule) (g : Geometry) (tol : ℚ) (atoms : List Nat) : Option RS := do
  guard (0 ≤ tol)
  let h ← readback? g atoms
  let f ← donorFrame? m g atoms
  guard (Consistent (faces f tol) h)
  return h

theorem stableHand_iff {m g tol atoms h} :
    stableHand? m g tol atoms = some h ↔ 0 ≤ tol ∧ readback? g atoms = some h ∧
      ∃ f, donorFrame? m g atoms = some f ∧ ∀ i j, i ≠ j → probe (faces f tol) i j = some h := by
  simp only [all_orders_iff]
  by_cases ht : 0 ≤ tol
  · cases hr : readback? g atoms with
    | none => simp [stableHand?,ht,hr]
    | some v =>
      cases hf : donorFrame? m g atoms with
      | none => simp [stableHand?,ht,hr,hf]
      | some f =>
        by_cases hv : v = h
        · subst v
          by_cases good : Consistent (faces f tol) h <;> simp [stableHand?,ht,hr,hf,good,guard]
        · by_cases good : Consistent (faces f tol) v <;> simp [stableHand?,ht,hr,hf,good,guard,hv]
  · simp [stableHand?,ht,guard]

open private donors? from TetraStereo.Engine.RingDonorRoutes
open private profile? bind_extends profile_extends from TetraStereo.Engine.RingAlkeneDonors

/-- Every positive comparison, and every computed exact tie, survives all
extensions of the tetrahedral readings used by the route evaluator. -/
theorem compare_extends {m read p q past out} {f g : RingAlkeneDonors.Hands}
    (more : ∀ a b, f a = some b → g a = some b)
    (ok : RingDonorRoutes.compare? m read f p q past = some out) :
    RingDonorRoutes.compare? m read g p q past = some out := by
  cases early : RingRule3Routes.rank? m read p q past with
  | some r => simpa only [RingDonorRoutes.compare?,early] using ok
  | none =>
    cases ds : donors? m read p q past with
    | none => simp [RingDonorRoutes.compare?,early,ds] at ok
    | some bundle =>
      obtain ⟨a,b,x,y⟩ := bundle
      cases result : RingAlkeneDonors.compareHands? (m.atomCount+2) x y f with
      | none => simp [RingDonorRoutes.compare?,early,ds,result] at ok
      | some r =>
        have got : RingAlkeneDonors.compareHands? (m.atomCount+2) x y g = some r := by
          apply bind_extends (profile_extends more _ 0 0 x) _ r result
          intro _
          apply bind_extends (profile_extends more _ 0 0 y)
          exact fun _ _ => id
        simpa [RingDonorRoutes.compare?,early,ds,got] using (by
          simpa [RingDonorRoutes.compare?,early,ds,result] using ok : Outcome.donors a b r = out)

/-- Arbitrary per-frame choices are a superset of bond-table reorderings. -/
def faceReading (m : RawMolecule) (geom : Geometry) (tol : ℚ)
    (choice : List Nat → Fin 4 × Fin 4) (atoms : List Nat) : Option RS := do
  let f ← donorFrame? m geom atoms
  let (i,j) := choice atoms
  probe (faces f tol) i j

theorem stable_compare {m read geom tol p q past out}
    (ok : RingDonorRoutes.compare? m read (stableHand? m geom tol) p q past = some out) :
    RingDonorRoutes.compare? m read (readback? geom) p q past = some out ∧
    ∀ choice : List Nat → Fin 4 × Fin 4, (∀ ats, (choice ats).1 ≠ (choice ats).2) →
      RingDonorRoutes.compare? m read (faceReading m geom tol choice) p q past = some out := by
  constructor
  · exact compare_extends (fun _ _ found => (stableHand_iff.mp found).2.1) ok
  · intro choice diff
    apply compare_extends _ ok
    intro ats hand found
    obtain ⟨_,_,frame,got,all⟩ := stableHand_iff.mp found
    simpa [faceReading,got] using all _ _ (diff ats)

/-- A coordinate endpoint whose assigned result is independent of every
choice of primary and fallback omitted tetrahedral neighbor. -/
def fromGeometryStable? (m : RawMolecule) (cfg : SpatialConfiguration) (tol : ℚ)
    (p q : Nat) (past : List Nat) : Option Outcome := do
  guard (0 ≤ tol)
  guard (RingAlkeneConfiguration.supportedWithIsotopes m && m.bondOrder p q == 2 &&
    cfg.positions.length == m.atomCount)
  let coord := fun i => cfg.positions[i]?
  RingDonorRoutes.compare? m (fun f => f.measure coord) (stableHand? m coord tol) p q past

theorem fromGeometryStable_sound {m cfg tol p q past out}
    (ok : fromGeometryStable? m cfg tol p q past = some out) :
    RingDonorRoutes.fromGeometry? m cfg p q past = some out := by
  by_cases pos : 0 ≤ tol
  · by_cases domain : (RingAlkeneConfiguration.supportedWithIsotopes m && m.bondOrder p q == 2 &&
        cfg.positions.length == m.atomCount) = true
    · simp only [fromGeometryStable?,pos,domain,guard_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at ok
      simpa [RingDonorRoutes.fromGeometry?,domain] using (stable_compare ok).1
    · simp [fromGeometryStable?,domain,pos,guard] at ok
  · simp [fromGeometryStable?,pos,guard] at ok

end TetraStereo.Engine.RingDonorGeometry
assert_kernel_only TetraStereo.Engine.RingDonorGeometry.all_orders_iff
assert_kernel_only TetraStereo.Engine.RingDonorGeometry.centroid_probe
assert_kernel_only TetraStereo.Engine.RingDonorGeometry.stable_compare
assert_kernel_only TetraStereo.Engine.RingDonorGeometry.neighbor_orders_iff
assert_kernel_only TetraStereo.Engine.RingDonorGeometry.fromGeometryStable_sound
