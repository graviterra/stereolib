import TetraStereo.Combinatorics.UniversalOrbitPuckerMotion
import TetraStereo.Combinatorics.UniversalOrbitGeometrySign

/-!
# Reversal of the marked pentagon

The middle site O is distinguished. Marking the two nearest neighbours
alike and the two farthest neighbours alike permits exactly one additional
exchange because the edge table must be preserved simultaneously.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

open HexagonStrip HexagonCage UniversalStereo
open Mirror

def edge (i j : Fin 5) : ℕ := if i+1 = j ∨ j+1 = i then 1 else 0
def labelled : Marking (Fin 5) := ⟨Fin.val,edge⟩
def paired : Marking (Fin 5) := ⟨![0,1,2,2,1],edge⟩

def rev : Equiv.Perm (Fin 5) where
  toFun := ![0,4,3,2,1]
  invFun := ![0,4,3,2,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem rev_allowed : Allowed paired rev := by
  constructor <;> decide

theorem paired_iff (π : Equiv.Perm (Fin 5)) :
    Allowed paired π ↔ π = Equiv.refl _ ∨ π = rev := by
  refine ⟨fun h => ?_,by rintro (rfl|rfl); exact Allowed.refl _; exact rev_allowed⟩
  have a : π 1 = 1 ∨ π 1 = 4 :=
    (by decide : ∀ i, paired.kind i = paired.kind 1 → i = 1 ∨ i = 4) _ (h.1 1)
  have determine : ∀ i j : Fin 5, paired.kind j = paired.kind i →
      (j = 1 ↔ i = 1) → edge 1 j = edge 1 i → j = i := by decide
  rcases a with a|a
  · left
    apply Equiv.ext
    intro i
    apply determine _ _ (h.1 i) (by exact ⟨fun t => π.injective (t.trans a.symm),by rintro rfl; exact a⟩)
    have b := h.2 1 i
    rw [a] at b
    exact b
  right
  apply Equiv.ext
  intro i
  have both := h.trans rev_allowed
  have e : (π.trans rev) 1 = 1 := by rw [Equiv.trans_apply,a]; rfl
  have b := both.2 1 i
  rw [e] at b
  exact rev.injective ((determine i _ (both.1 i) ⟨fun t => (π.trans rev).injective (t.trans e.symm),by rintro rfl; exact e⟩ b).trans (rev.symm_apply_apply i).symm)

def twist (v : V) : V := !₂[-v 1,-v 0,-v 2]

def turn : V ≃ₗᵢ[ℝ] V where
  toFun := twist
  invFun := twist
  left_inv v := by ext i; fin_cases i <;> simp [twist]
  right_inv v := by ext i; fin_cases i <;> simp [twist]
  map_add' v w := by ext i; fin_cases i <;> simp [twist,add_comm]
  map_smul' s v := by ext i; fin_cases i <;> simp [twist]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [normXYZ,twist,add_comm]

theorem turn_direct : Shape.Direct turn := by
  intro u v w
  change det (twist u) (twist v) (twist w) = _
  simp [det,twist]
  ring

theorem symmetric_pose (x z : ℝ) :
    Proper (pose x x z z) ((-pose x x z z) ∘ rev) := by
  refine ⟨turn,0,turn_direct,fun i => ?_⟩
  change twist (pose x x z z i) + 0 = -(pose x x z z (rev i))
  rw [add_zero]
  ext j
  fin_cases i <;> fin_cases j <;> simp [twist,rev,pose]

def delta (p : Fin 5 → V) := volumeAt 0 p 1 4 2 - volumeAt 0 p 1 4 3
def hand (x : Axes) := delta (decode x)

theorem delta_rev (p : Fin 5 → V) : delta (p ∘ rev) = delta p := by
  change volumeAt 0 p 4 1 3 - volumeAt 0 p 4 1 2 = _
  unfold delta volumeAt det
  ring

theorem delta_proper {p q : Fin 5 → V} (h : Proper p q) : delta p = delta q := by
  have e := ((sameShape_iff 0 _ _).mpr h).2
  rw [delta,delta,e,e]

theorem marked_invariant {p q : Axes} (e : orbit paired false p = orbit paired false q) :
    hand p = hand q := by
  obtain ⟨π,h,m⟩ := orbit_proper_iff.mp e
  rw [hand,hand,delta_proper m]
  rcases (paired_iff π).mp h with rfl|rfl
  · rfl
  exact delta_rev _

theorem hand_neg (p : Axes) : hand (-p) = -hand p := by
  change delta (-decode p) = -delta (decode p)
  rw [delta,delta,Atlas.volume_neg,Atlas.volume_neg]
  ring

theorem hand_cont : Continuous hand := by
  have c : Continuous (fun p : Axes => decode p) := by
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    exact continuous_pi fun j => continuous_apply (i,j)
  unfold hand delta volumeAt det
  fun_prop

theorem descriptor (D : Set Axes) : Pseudoscalar paired D hand :=
  ⟨hand_cont.continuousOn,fun _ _ _ _ e => (marked_invariant e).symm,
    fun _ _ _ _ e => (marked_invariant e).trans (hand_neg _)⟩

assert_kernel_only rev_allowed
assert_kernel_only paired_iff
assert_kernel_only turn_direct
assert_kernel_only symmetric_pose
assert_kernel_only delta_rev
assert_kernel_only delta_proper
assert_kernel_only marked_invariant
assert_kernel_only hand_neg
assert_kernel_only hand_cont
assert_kernel_only descriptor
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
