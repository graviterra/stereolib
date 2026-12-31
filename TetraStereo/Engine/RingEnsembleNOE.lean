import TetraStereo.Engine.RingProtonContacts

/-!
# Two inverse-sixth moments can conceal both joint signs

Counterexample in the unrestricted two-sphere test. These are geometric
contributions with a common prefactor, without any assertion of actual
NOESY measurements or dynamics of the molecule.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingEnsembleNOE

open OneCenter RingDiolCrystal RingDiolRelative RingOrientationTransfer
open RingDiolTargets (d2 d2_cast)
open RingProtonContacts (flag flag_iff)
open TetraStereo.Combinatorics.HexagonStrip (V)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def distanceSignal (s : SpatialConfiguration) (i j : Idx) : ℚ :=
  1 / (d2 s i j)^3

/-- H1A to H5A, H2A to H6A, in common units. -/
def signal (s : SpatialConfiguration) : ℚ × ℚ :=
  (distanceSignal s 12 18, distanceSignal s 13 19)

def Valid (s : SpatialConfiguration) : Prop :=
  s.positions.length = 24 ∧ s.positions.Nodup ∧
  (∀ i : Idx, i ≠ 12 → i ≠ 13 → pts s i = pts original i) ∧
  d2 s 12 0 = d2 original 12 0 ∧ d2 s 13 1 = d2 original 13 1 ∧
  0 < d2 s 12 18 ∧ 0 < d2 s 13 19

instance (s : SpatialConfiguration) : Decidable (Valid s) := by
  unfold Valid
  infer_instance

private theorem length {s : SpatialConfiguration} {i j : Idx}
    (e : d2 s i j = d2 original i j) :
    ‖placed s i - placed s j‖ = ‖ref i - ref j‖ := by
  have eq := congrArg (fun z : ℚ => (z : ℝ)) e
  simp only [d2_cast] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

private theorem from_signal {s : SpatialConfiguration} {i j : Idx}
    (e : distanceSignal s i j = distanceSignal original i j) :
    ‖placed s i - placed s j‖ = ‖ref i - ref j‖ := by
  simp only [distanceSignal, one_div, inv_inj] at e
  exact length ((Odd.strictMono_pow (by decide : Odd 3)).injective e)

theorem static (s : SpatialConfiguration) (v : Valid s) (e : signal s = signal original) :
    hands s = (some .R,some .R) := by
  have fix (i : Idx) (u : i ≠ 12) (w : i ≠ 13) : placed s i = ref i := by
    ext j
    change (RingAlkenePlanarity.scalar (pts s) (i,j) : ℝ) =
      ↑(RingAlkenePlanarity.scalar (pts original) (i,j))
    simp only [RingAlkenePlanarity.scalar, v.2.2.1 i u w]
  have ba := length v.2.2.2.1
  have bb := length v.2.2.2.2.1
  have a := from_signal (s := s) (i := 12) (j := 18) (congrArg Prod.fst e)
  have b := from_signal (s := s) (i := 13) (j := 19) (congrArg Prod.snd e)
  rw [fix 0 (by decide) (by decide)] at ba
  rw [fix 1 (by decide) (by decide)] at bb
  rw [fix 18 (by decide) (by decide)] at a
  rw [fix 19 (by decide) (by decide)] at b
  have fa := (flag_iff 0 first 18).mp (by decide +kernel) (placed s 12) ba a
  have fb := (flag_iff 1 second 19).mp (by decide +kernel) (placed s 13) bb b
  have t : 0 < vol (placed s) twist := by
    unfold vol twist
    simp only [fix 4 (by decide) (by decide), fix 5 (by decide) (by decide), fix 3 (by decide) (by decide), fix 6 (by decide) (by decide)]
    exact signs.2.2.1
  have x : vol (placed s) first < 0 := by
    unfold vol first
    simp only [fix 8 (by decide) (by decide), fix 1 (by decide) (by decide), fix 7 (by decide) (by decide)]
    exact fa
  have y : vol (placed s) second < 0 := by
    unfold vol second
    simp only [fix 9 (by decide) (by decide), fix 0 (by decide) (by decide), fix 2 (by decide) (by decide)]
    exact fb
  rw [decode_hands s v.1 (mul_neg_of_neg_of_pos x t) (mul_neg_of_neg_of_pos y t)]
  rw [← qvol_cast] at t
  have bit : 0 < qvol s twist := by exact_mod_cast t
  simp [twistBit, bit]

/-- Near uses a half-turn around 3x+v. Far reverses the bond. -/
def put (i j t : Idx) (near : Bool) : CartesianPoint3 :=
  let o := pts original i
  let x := o.displacement (pts original j)
  let v := o.displacement (pts original t)
  let w : RationalVector3 := ⟨3*x.x+v.x,3*x.y+v.y,3*x.z+v.z⟩
  let k := if near then 2 * x.dot w / w.dot w else 0
  ⟨o.x+k*w.x-x.x, o.y+k*w.y-x.y, o.z+k*w.z-x.z⟩

def state (a b : Bool) : SpatialConfiguration :=
  ⟨(original.positions.set 12 (put 0 12 18 a)).set 13 (put 1 13 19 b)⟩

def rs := state true false
def sr := state false true
def ss := state false false

theorem members :
    Valid original ∧ Valid rs ∧ Valid sr ∧ Valid ss ∧
    hands original = (some .R,some .R) ∧ hands rs = (some .R,some .S) ∧
    hands sr = (some .S,some .R) ∧ hands ss = (some .S,some .S) := by
  decide +kernel

def wtA : ℚ := ((signal original).1 - (signal ss).1) / ((signal rs).1 - (signal ss).1)
def wtB : ℚ := ((signal original).2 - (signal ss).2) / ((signal sr).2 - (signal ss).2)
def wtC := 1 - wtA - wtB

def mix (f : SpatialConfiguration → ℚ) :=
  wtA * f rs + wtB * f sr + wtC * f ss

theorem collision :
    0 < wtA ∧ 0 < wtB ∧ 0 < wtC ∧ wtA + wtB + wtC = 1 ∧
    mix (fun s => (signal s).1) = (signal original).1 ∧
    mix (fun s => (signal s).2) = (signal original).2 := by
  decide +kernel

theorem weights :
    402375 / 1000000 < wtA ∧ wtA < 402376 / 1000000 ∧
    350672 / 1000000 < wtB ∧ wtB < 350673 / 1000000 := by
  decide +kernel

/-- Mass t on the reference state, the remainder on the three alternatives. -/
noncomputable def average (t : ℝ) (f : SpatialConfiguration → ℚ) : ℝ :=
  t * f original + (1-t) * wtA * f rs + (1-t) * wtB * f sr + (1-t) * wtC * f ss

def joint (s : SpatialConfiguration) : ℚ :=
  if hands s = (some .R,some .R) then 1 else 0

theorem moment (t : ℝ) (f : SpatialConfiguration → ℚ) :
    average t f = t * f original + (1-t) * (mix f : ℝ) := by
  unfold average mix
  push_cast
  ring

theorem any_fraction (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    0 ≤ (1-t) * wtA ∧ 0 ≤ (1-t) * wtB ∧ 0 ≤ (1-t) * wtC ∧
    average t (fun _ => 1) = 1 ∧
    average t (fun s => (signal s).1) = (signal original).1 ∧
    average t (fun s => (signal s).2) = (signal original).2 ∧
    average t joint = t ∧ 0 ≤ t := by
  obtain ⟨a,b,c,_,x,y⟩ := collision
  have n : mix (fun _ => 1) = 1 := by decide +kernel
  have j : mix joint = 0 := by decide +kernel
  have o : joint original = 1 := by decide +kernel
  refine ⟨mul_nonneg (sub_nonneg.mpr hi) (by exact_mod_cast a.le),
    mul_nonneg (sub_nonneg.mpr hi) (by exact_mod_cast b.le),
    mul_nonneg (sub_nonneg.mpr hi) (by exact_mod_cast c.le), ?_, ?_, ?_, ?_,lo⟩
  · rw [moment, n]
    simp
  · rw [moment, x]
    ring
  · rw [moment, y]
    ring
  · rw [moment,j,o]
    simp

assert_kernel_only static
assert_kernel_only members
assert_kernel_only collision
assert_kernel_only weights
assert_kernel_only moment
assert_kernel_only any_fraction

end TetraStereo.Engine.RingEnsembleNOE
