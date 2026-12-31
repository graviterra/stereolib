import TetraStereo.Engine.RingDiolRelative
import TetraStereo.Engine.RingDiolHydrogen

/-!
# Exact counterexamples for single distance queries on the diol

Fix all sites except one hydrogen. A half-turn of its ray about the axis
from its parent to a candidate target preserves both measured distances.
For every other heavy target and even for the opposite hydrogen we exhibit
a strictly reversed ligand volume. These placements test distance constraints
only. The angle restrictions of RingDiolAngles are deliberately absent.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingDiolTargets

open OneCenter RingDiolCrystal RingDiolRelative RingOrientationTransfer
open RingDiolHydrogen (bend bend_cast pos)
open TetraStereo.Combinatorics.HexagonStrip (V det)
open scoped InnerProductSpace

/-- The half-turn about the axis C–T. At T = C take central inversion. -/
def turned (c h t : Idx) : CartesianPoint3 :=
  let o := pts original c
  let u := o.displacement (pts original h)
  let w := o.displacement (pts original t)
  let k := 2 * u.dot w / w.dot w
  ⟨o.x + k*w.x - u.x, o.y + k*w.y - u.y, o.z + k*w.z - u.z⟩

def trial (c h t : Idx) : SpatialConfiguration :=
  ⟨original.positions.set h.val (turned c h t)⟩

def d2 (s : SpatialConfiguration) (i j : Idx) := bend s j.val i.val i.val

theorem d2_cast (s : SpatialConfiguration) (i j : Idx) :
    (d2 s i j : ℝ) = ‖placed s i - placed s j‖^2 := by
  rw [d2, bend_cast, real_inner_self_eq_norm_sq]
  rfl

/-- A rational strict sign reversal that keeps the two specified lengths. -/
def Checked (c t : Idx) (q : Q Idx) : Prop :=
  let h := q.1
  let s := trial c h t
  d2 s h c = d2 original h c ∧ d2 s h t = d2 original h t ∧ 0 < qvol s q ∧
    pts s c = pts original c ∧ pts s t = pts original t ∧
    pts s q.2.1 = pts original q.2.1 ∧ pts s q.2.2.1 = pts original q.2.2.1 ∧
    pts s q.2.2.2 = pts original q.2.2.2 ∧ s.positions.Nodup

instance (c t : Idx) (q : Q Idx) : Decidable (Checked c t q) := by
  unfold Checked
  dsimp only
  infer_instance

def Reversal (c t : Idx) (q : Q Idx) : Prop :=
  ∃ x : V, ‖x - ref c‖ = ‖ref q.1 - ref c‖ ∧ ‖x - ref t‖ = ‖ref q.1 - ref t‖ ∧
    0 < det (ref q.2.1 - x) (ref q.2.2.1 - x) (ref q.2.2.2 - x)

theorem reversed {c t : Idx} {q : Q Idx} (h : Checked c t q) : Reversal c t q := by
  let s := trial c q.1 t
  obtain ⟨hc,ht,hv,e1,e2,e3,e4,e5,_⟩ := h
  have fix (i : Idx) (e : pts s i = pts original i) : placed s i = ref i := by
    ext j
    change (RingAlkenePlanarity.scalar (pts s) (i,j) : ℝ) =
      ↑(RingAlkenePlanarity.scalar (pts original) (i,j))
    simp only [RingAlkenePlanarity.scalar, e]
  have lengths (i : Idx) (hd : d2 s q.1 i = d2 original q.1 i)
      (e : pts s i = pts original i) :
      ‖placed s q.1 - ref i‖ = ‖ref q.1 - ref i‖ := by
    have eq := congrArg (fun z : ℚ => (z : ℝ)) hd
    simp only [d2_cast, fix i e] at eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq
  refine ⟨placed s q.1, lengths c hc e1, lengths t ht e2, ?_⟩
  have v : 0 < vol (placed s) q := by
    rw [← qvol_cast]
    exact_mod_cast hv
  rw [vol, fix _ e3, fix _ e4, fix _ e5] at v
  exact v

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem first_fails (t : Idx) (target : t.val < 10 ∨ t = 13) (miss : t ≠ 4) :
    Reversal 0 t first := by
  have all : ∀ i : Idx, (i.val < 10 ∨ i = 13) → i ≠ 4 → Checked 0 i first := by
    decide +kernel
  exact reversed (all t target miss)

theorem second_fails (t : Idx) (target : t.val < 10 ∨ t = 12) (miss : t ≠ 8) :
    Reversal 1 t second := by
  have all : ∀ i : Idx, (i.val < 10 ∨ i = 12) → i ≠ 8 → Checked 1 i second := by
    decide +kernel
  exact reversed (all t target miss)

assert_kernel_only d2_cast
assert_kernel_only reversed
assert_kernel_only first_fails
assert_kernel_only second_fails

end TetraStereo.Engine.RingDiolTargets
