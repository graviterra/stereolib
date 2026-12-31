import TetraStereo.Engine.RingAlkenePlanarity

/-!
# A distance that can be forgotten for Z but is needed to reject a reading

The first geometry is the computational cyclooctene record on line 9 of
`validation/ring-chronology/random-rings/cyclic-alkene-configuration/cases.jsonl`
(seed 193726). The stored unit is 0.0001 Å. The second geometry was constructed
by rotating one methylene group. This is a bond-length model with a retained
four-ray observation, without an energy or experimental stability assumption.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingCycloocteneErasure

open OneCenter RingAlkeneAuxiliary
open RingAlkenePlanarity (placement scalar)
open RingAlkeneReportSign (point)
open TetraStereo.Combinatorics.HexagonStrip (V)
open private RingAlkenePlanarity.square RingAlkenePlanarity.square_cast from
  TetraStereo.Engine.RingAlkenePlanarity

def ring : RawMolecule where
  atoms := (List.range 22).map fun i =>
    if [2,4,6,8,9,12,14,19].contains i then .aliphatic .C else .aliphatic .H
  bonds := ⟨2,9,.double⟩ :: ([(9,8),(8,4),(4,6),(6,19),(19,14),(14,12),(12,2),
    (2,10),(9,0),(8,3),(8,11),(4,21),(4,13),(6,5),(6,7),(19,18),(19,16),
    (14,1),(14,20),(12,17),(12,15)] : List (Nat × Nat)).map fun (i,j) => ⟨i,j,.single⟩

def saved : SpatialConfiguration :=
  ⟨[⟨5751,29652,2496⟩,⟨3347,-4994,9302⟩,⟨16733,12358,3721⟩,⟨-9547,13727,-14196⟩,
    ⟨-14794,2196,2615⟩,⟨-16230,-9779,-14652⟩,⟨-14381,-11370,-4003⟩,⟨-21899,-17706,583⟩,
    ⟨-8680,14066,-3143⟩,⟨4898,18818,1134⟩,⟨24680,18738,6570⟩,⟨-15299,23005,-791⟩,
    ⟨20512,-2523,3216⟩,⟨-14995,1734,13830⟩,⟨8394,-9261,69⟩,⟨25572,-4880,12877⟩,
    ⟨-2106,-26649,6113⟩,⟨28509,-3355,-4411⟩,⟨-12,-25087,-11271⟩,⟨-1032,-19125,-1731⟩,
    ⟨6659,-3656,-9569⟩,⟨-26080,4090,1240⟩]⟩

/-- Rotate 4 and its hydrogens 13 and 21 about the line through 8 and 6.
For u = p₆ − p₈ and v = pᵢ − p₈, the displacement used here is
2 (k (u × v) + u × (u × v)) / (k² + ‖u‖²) with k = 500000. -/
def turned : SpatialConfiguration :=
  let ps := saved.positions.set 4
    ⟨-104343180521330/6775141381,587846048835104/250680231097,559279682516723/250680231097⟩
  let ps := ps.set 13
    ⟨-113419191812967/6775141381,536604432830342/250680231097,3352916522579108/250680231097⟩
  ⟨ps.set 21
    ⟨-179408515008856/6775141381,1061042238405242/250680231097,-81433228632342/250680231097⟩⟩

def frame : RingAlkeneAuxiliary.Frame := ⟨2,9,12,10,8,0⟩
def answer : Report := ⟨⟨12,10,none⟩,⟨8,0,none⟩,.Z⟩
def Face (s : SpatialConfiguration) : Prop :=
  s.positions.length = ring.atomCount ∧ frame.measure (fun i => s.positions[i]?) = some true

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem row : fromReadings? ring [(frame,some true)] 2 9 = some answer := by
  decide +kernel

/-- Within the retained face, no further positions are needed for this report. -/
theorem face_report {s : SpatialConfiguration} (h : Face s) :
    fromRaw? ring s 2 9 = some answer := by
  have fs : frames ring = [frame] := by decide +kernel
  simpa [fromRaw?, h.1, fs, h.2] using row

theorem faces : Face saved ∧ Face turned := by
  unfold Face
  decide +kernel

theorem reports :
    fromRaw? ring saved 2 9 = some answer ∧ fromRaw? ring turned 2 9 = some answer :=
  ⟨face_report faces.1, face_report faces.2⟩

/-- Neither rational input is exactly planar. -/
theorem views :
    RingAlkeneStrictReadout.view? ring saved 2 9 = some (.Z,false) ∧
    RingAlkeneStrictReadout.view? ring turned 2 9 = some (.Z,false) := by
  unfold RingAlkeneStrictReadout.view?
  rw [reports.1, reports.2]
  decide +kernel

noncomputable def xyz (s : SpatialConfiguration) := placement (point s)

private theorem distinct (s : SpatialConfiguration) (n : s.positions.length = 22)
    (nd : s.positions.Nodup) : Function.Injective (fun i : Fin 22 => xyz s i.val) := by
  intro i j e
  have c (k : Fin 3) : scalar (point s) (i.val,k) = scalar (point s) (j.val,k) :=
    Rat.cast_injective (α := ℝ) (congrArg (fun v : V => v k) e)
  have ext (a b : CartesianPoint3) (x : a.x = b.x) (y : a.y = b.y) (z : a.z = b.z) :
      a = b := by
    cases a
    cases b
    rw [CartesianPoint3.mk.injEq]
    exact ⟨x,y,z⟩
  have eq := ext (point s i.val) (point s j.val) (c 0) (c 1) (c 2)
  have pos (k : Fin 22) : point s k.val = s.positions.get ⟨k.val, by rw [n]; exact k.isLt⟩ := by
    rw [point, List.getElem?_eq_getElem (show k.val < s.positions.length by rw [n]; exact k.isLt)]
    rfl
  rw [pos i, pos j] at eq
  exact Fin.ext (congrArg (@Fin.val s.positions.length) (List.nodup_iff_injective_get.mp nd eq))

theorem injective :
    Function.Injective (fun i : Fin 22 => xyz saved i.val) ∧
    Function.Injective (fun i : Fin 22 => xyz turned i.val) :=
  ⟨distinct saved (by decide +kernel) (by decide +kernel),
    distinct turned (by decide +kernel) (by decide +kernel)⟩

def Fixed (p : Nat → V) : Prop :=
  ∀ e ∈ ring.bonds, ‖p e.source - p e.target‖ = ‖xyz saved e.source - xyz saved e.target‖

theorem fixed_lengths : Fixed (xyz turned) := by
  have all : ring.bonds.all (fun e => decide
      (RingAlkenePlanarity.square (point turned) e.source e.target =
       RingAlkenePlanarity.square (point saved) e.source e.target)) = true := by decide +kernel
  intro e he
  have ok := of_decide_eq_true (List.all_eq_true.mp all e he)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold xyz
  rw [← RingAlkenePlanarity.square_cast, ← RingAlkenePlanarity.square_cast, ok]

/-- Squared separations in the raw length unit. -/
theorem measurements :
    RingAlkenePlanarity.square (point saved) 4 9 = 666259109 ∧
    RingAlkenePlanarity.square (point turned) 4 9 = 171617666659655634485/250680231097 ∧
    RingAlkenePlanarity.square (point saved) 8 4 = 211432460 ∧
    RingAlkenePlanarity.square (point saved) 9 8 = 225236317 := by decide +kernel

noncomputable def reading (p : Nat → V) : ℝ := ‖p 4 - p 9‖ / 10000

/-- The two readings lie on opposite sides of 2.60 Å. -/
theorem separates : reading (xyz saved) < 13/5 ∧ 13/5 < reading (xyz turned) := by
  have left : ‖xyz saved 4 - xyz saved 9‖ < 26000 := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 26000)).mp
    rw [xyz, ← RingAlkenePlanarity.square_cast, measurements.1]
    norm_num
  have right : 26000 < ‖xyz turned 4 - xyz turned 9‖ := by
    apply (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 26000) (norm_nonneg _)).mp
    rw [xyz, ← RingAlkenePlanarity.square_cast, measurements.2.1]
    norm_num
  unfold reading
  constructor <;> linarith only [left, right]

/-- A reading of 3 Å is impossible even if all stereo restrictions are
removed. Two of the fixed bonds alone suffice. -/
theorem rejects_three {p : Nat → V} (h : Fixed p) : reading p < 3 := by
  have a : ‖p 8 - p 4‖ < 14600 := by
    have e := h ⟨8,4,.single⟩ (by decide +kernel)
    change ‖p 8 - p 4‖ = ‖xyz saved 8 - xyz saved 4‖ at e
    rw [e]
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 14600)).mp
    rw [xyz, ← RingAlkenePlanarity.square_cast, measurements.2.2.1]
    norm_num
  have b : ‖p 9 - p 8‖ < 15100 := by
    have e := h ⟨9,8,.single⟩ (by decide +kernel)
    change ‖p 9 - p 8‖ = ‖xyz saved 9 - xyz saved 8‖ at e
    rw [e]
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 15100)).mp
    rw [xyz, ← RingAlkenePlanarity.square_cast, measurements.2.2.2]
    norm_num
  have triangle := dist_triangle (p 9) (p 8) (p 4)
  simp only [dist_eq_norm] at triangle
  rw [reading, norm_sub_rev (p 4)]
  linarith only [a,b,triangle]

/-- The domain uses all rational input configurations with the saved lengths,
distinct sites and the one retained four-ray observation. -/
def Admitted (s : SpatialConfiguration) : Prop :=
  Face s ∧ Function.Injective (fun i : Fin 22 => xyz s i.val) ∧ Fixed (xyz s)

def Feasible (z : ℝ) : Prop :=
  ∃ s, Admitted s ∧ reading (xyz s) = z

def Attainable (z : ℝ) (a : Option Report) : Prop :=
  ∃ s, Admitted s ∧ reading (xyz s) = z ∧ fromRaw? ring s 2 9 = a

/-- The distance is needed only for feasibility. This quantifies over every
input in the stated domain, including any other admissible ring shapes. -/
theorem attainable_iff (z : ℝ) (a : Option Report) :
    Attainable z a ↔ Feasible z ∧ a = some answer := by
  constructor
  · rintro ⟨s,hs,hz,ha⟩
    exact ⟨⟨s,hs,hz⟩,ha.symm.trans (face_report hs.1)⟩
  rintro ⟨⟨s,hs,hz⟩,rfl⟩
  exact ⟨s,hs,hz,face_report hs.1⟩

theorem feasible_split :
    (∃ z, z < 13/5 ∧ Attainable z (some answer)) ∧
    (∃ z, 13/5 < z ∧ Attainable z (some answer)) ∧ ¬ Feasible 3 := by
  have base : Admitted saved := ⟨faces.1, injective.1, fun _ _ => rfl⟩
  have other : Admitted turned := ⟨faces.2, injective.2, fixed_lengths⟩
  refine ⟨⟨_, separates.1, saved, base, rfl, reports.1⟩,
    ⟨_, separates.2, turned, other, rfl, reports.2⟩, ?_⟩
  rintro ⟨s,hs,hz⟩
  exact (rejects_three hs.2.2).ne hz

assert_kernel_only attainable_iff
assert_kernel_only feasible_split
assert_kernel_only face_report
assert_kernel_only faces
assert_kernel_only reports
assert_kernel_only views
assert_kernel_only injective
assert_kernel_only fixed_lengths
assert_kernel_only measurements
assert_kernel_only separates
assert_kernel_only rejects_three

end TetraStereo.Engine.RingCycloocteneErasure
