import TetraStereo.Combinatorics.UniversalOrbitTensorPentagonRank
import TetraStereo.Combinatorics.UniversalOrbitPuckerComponents
import TetraStereo.Combinatorics.UniversalOrbitHingeClearance

/-!
# The continuation obstruction occurs in a single hand of an embedded ring

Spatial predicates for the negative arm chart, with four unit bonds and
three right angles. The closing bond has squared length k in [1,2).
Nonincident edges stay apart with squared gap at least (3-k)/4.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Hinge UniversalStereo HexagonStrip Set Mirror
open scoped InnerProductSpace
noncomputable section

structure Spatial (k : ℝ) (p : Fin 5 → V) : Prop where
  bounds : k ∈ Ico (1:ℝ) 2
  sides : ∀ i : Fin 5, ‖p i - p (i+1)‖^2 = if i = 2 then k else 1
  right : ⟪p 1-p 0,p 4-p 0⟫_ℝ = 0 ∧ ⟪p 0-p 1,p 2-p 1⟫_ℝ = 0 ∧
      ⟪p 0-p 4,p 3-p 4⟫_ℝ = 0
  spaced : ∀ i j, i ≠ j → 1 ≤ ‖p i-p j‖^2

variable {p : Fin 5 → V} {k u v : ℝ}

theorem Spatial.injective (s : Spatial k p) : Function.Injective p := by
  intro i j e
  by_contra ne
  have low := s.spaced i j ne
  rw [e,sub_self,norm_zero] at low
  norm_num at low

theorem Spatial.gap (r : Spatial k p) {i j : Fin 5} (a : i ≠ j) (b : i ≠ j+1) (c : i+1 ≠ j)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (3-k)/4 ≤ ‖p i + s • (p (i+1)-p i) - (p j + t • (p (j+1)-p j))‖^2 := by
  have g := clearance (r.sides i).le (r.sides j).le (r.spaced i j a)
    (r.spaced _ _ c) (r.spaced _ _ b) (r.spaced _ _ (mt add_right_cancel a)) hs ht
  refine le_trans ?_ g
  split_ifs with d e e
  · exact (a (d.trans e.symm)).elim
  all_goals linarith only [r.bounds.1]

private theorem geometry {x y z w : ℝ} (hx : x^2+w^2 = 1) (hy : y^2+z^2 = 1)
    (e : (1-x)^2+(1-y)^2+(z-w)^2 = k) (hk : k ∈ Ico (1:ℝ) 2) :
    Spatial k (Hinge.pose x y z w) := by
  refine ⟨hk,?_,?_,?_⟩
  · intro i
    fin_cases i
    · change ‖Hinge.pose x y z w 0 - Hinge.pose x y z w 1‖^2 = 1
      simp [Hinge.pose,normXYZ]
    · change ‖Hinge.pose x y z w 1 - Hinge.pose x y z w 2‖^2 = 1
      simp [Hinge.pose,normXYZ]
      linarith only [hx,hy,e]
    · change ‖Hinge.pose x y z w 2 - Hinge.pose x y z w 3‖^2 = k
      simp [Hinge.pose,normXYZ]
      linarith only [hx,hy,e]
    · change ‖Hinge.pose x y z w 3 - Hinge.pose x y z w 4‖^2 = 1
      simp [Hinge.pose,normXYZ]
      linarith only [hx,hy,e]
    · change ‖Hinge.pose x y z w 4 - Hinge.pose x y z w 0‖^2 = 1
      simp [Hinge.pose,normXYZ]
  · simp [Hinge.pose,dotXYZ]
  intro i j ne
  have up : ∀ a b : Fin 5, a < b → 1 ≤ ‖Hinge.pose x y z w a - Hinge.pose x y z w b‖^2 := by
    intro a b lt
    fin_cases a <;> fin_cases b <;> try omega
    all_goals simp [normXYZ,Hinge.pose]
    all_goals linarith only [hx,hy,e,hk.1,sq_nonneg (1-x),sq_nonneg (1-y),sq_nonneg z,sq_nonneg w]
  rcases lt_or_gt_of_ne ne with l|l
  · exact up i j l
  rw [norm_sub_rev]
  exact up j i l

theorem placement_spatial (h : sep u v ∈ Ico (1:ℝ) 2) :
    Spatial (sep u v) (placement u v) :=
  geometry (arm_unit u) (arm_unit v) (by unfold sep spanSq hinge; dsimp) h

def frame (r : ℝ × ℝ) := place (hinge r)

theorem frame_cont : Continuous frame := place_cont.comp continuous_hinge

theorem negative_hand (hu : 0 ≤ u) (hv : v < 0) : hand (frame (u,v)) < 0 := by
  simp only [frame,Hinge.hand,place,decode_encode,hand_pose,hinge,arm]
  exact sub_neg.mpr ((div_neg_of_neg_of_pos (by linarith only [hv]) (by positivity)).trans_le
    (div_nonneg (by linarith only [hu]) (by positivity)))

theorem negative_chiral (hu : 0 ≤ u) (hv : v < 0) : Chiral paired (frame (u,v)) := by
  intro e
  have g := marked_invariant e
  rw [hand_neg] at g
  linarith only [g,negative_hand hu hv]

theorem unit_branch {i : Input} {y : Scalar} (h : relation 1 1 true i y) :
    frame (i.val,y ()) ∈ chiralSpace ∧ hand (frame (i.val,y ())) < 0 := by
  obtain ⟨n,m⟩ := (ring_iff true (atValue i.val) y).mp h
  have g : frame (i.val,y ()) ∈ space := by
    rw [in_space,frame,place,decode_encode]
    exact m
  exact ⟨⟨g,negative_chiral i.property.1 (n rfl).2⟩,negative_hand i.property.1 (n rfl).2⟩

theorem one_component {i j : Input} {y z : Scalar} (h : relation 1 1 true i y)
    (g : relation 1 1 true j z) :
    JoinedIn chiralSpace (frame (i.val,y ())) (frame (j.val,z ())) :=
  (component_iff (unit_branch h).1 (unit_branch g).1).mpr
    (mul_pos_of_neg_of_neg (unit_branch h).2 (unit_branch g).2)

assert_kernel_only Spatial.injective
assert_kernel_only Spatial.gap
assert_kernel_only placement_spatial
assert_kernel_only frame_cont
assert_kernel_only negative_hand
assert_kernel_only negative_chiral
assert_kernel_only unit_branch
assert_kernel_only one_component
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
