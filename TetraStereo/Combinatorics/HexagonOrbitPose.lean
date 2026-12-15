import TetraStereo.Combinatorics.HexagonOrbitFrame
import TetraStereo.Combinatorics.HexagonRealizeEdges

/-!
# Seven oriented measurements and proper rigid motions

The first and last signs measure which side of the plane containing the
rung axis and the adjacent rail step holds the terminal middle site. The
other signs are precisely the five prescribed local determinants.
-/

namespace TetraStereo.Combinatorics.HexagonOrbit

open TetraStereo.Combinatorics.HexagonStrip
open scoped InnerProductSpace

noncomputable section

structure Pose where
  A : ℕ → V
  X : ℕ → V
  B : ℕ → V
  ideal : Ideal 6 A X B

namespace Pose

def fits (p : Pose) := Embedded 6 p.A p.X p.B
def axis (p : Pose) := p.A 0 - p.B 0
def edge (p : Pose) := step p.A
def arm (p : Pose) (i : ℕ) := p.X i - p.A i

def readBit (p : Pose) (j : ℕ) : Bool :=
  if j = 0 then decide (0 < det (p.arm 0) (p.edge 0) p.axis)
  else if j = 6 then decide (0 < det (p.arm 6) (p.edge 5) p.axis)
  else hand p.A p.X (j-1)

theorem internal (p : Pose) (i : ℕ) (hi : i < 5) :
    p.readBit (i+1) = hand p.A p.X i := by
  simp [readBit, show i+1 ≠ 6 by omega]

def frame (p : Pose) : Frame where
  u := p.edge 0
  v := p.edge 1
  t := p.axis
  uu := p.ideal.first.bond 0 (by decide)
  vv := p.ideal.first.bond 1 (by decide)
  tt := p.ideal.rung 0 (by decide)
  uv := p.ideal.first.turn 0 (by decide)
  ut := p.ideal.perp (by decide) 0 (by decide)
  vt := p.ideal.perp (by decide) 1 (by decide)

/-- A proper rigid motion acts on all 21 labelled sites. Unused tail
values of the three coordinate functions have no significance. -/
def Congruent (p q : Pose) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (b : V), (∀ x y z, det (R x) (R y) (R z) = det x y z) ∧
    ∀ i, i ≤ 6 → R (p.A i) + b = q.A i ∧ R (p.X i) + b = q.X i ∧ R (p.B i) + b = q.B i

def SameBits (p q : Pose) := ∀ j, j < 7 → p.readBit j = q.readBit j

variable {p q : Pose}

theorem Congruent.bits (h : p.Congruent q) : p.SameBits q := by
  obtain ⟨R,b,hR,hp⟩ := h
  have hu (j : ℕ) (hj : j < 6) : q.edge j = R (p.edge j) := by
    rw [edge, step, edge, step, map_sub, ← (hp _ hj).1, ← (hp _ hj.le).1, add_sub_add_right_eq_sub]
  have ht : q.axis = R p.axis := by
    rw [axis, axis, map_sub, ← (hp 0 (by decide)).1, ← (hp 0 (by decide)).2.2,
        add_sub_add_right_eq_sub]
  have hx (j : ℕ) (hj : j ≤ 6) : q.arm j = R (p.arm j) := by
    rw [arm, arm, map_sub, ← (hp _ hj).1, ← (hp _ hj).2.1, add_sub_add_right_eq_sub]
  intro j hj
  by_cases hz : j = 0
  · subst j
    simp only [readBit, if_true, hx 0 (by decide), hu 0 (by decide), ht, hR]
  by_cases he : j = 6
  · subst j
    simp only [readBit, if_true, if_neg (by decide : 6 ≠ 0), hx 6 (by decide),
      hu 5 (by decide), ht, hR]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [p.internal i (by omega), q.internal i (by omega), p.ideal.turn_sign i (by omega),
    q.ideal.turn_sign i (by omega)]
  change decide (0 < det (p.edge i) (p.edge (i+1)) p.axis) =
    decide (0 < det (q.edge i) (q.edge (i+1)) q.axis)
  rw [hu i (by omega), hu (i+1) (by omega), ht, hR]

theorem Congruent.fits (h : p.Congruent q) (he : p.fits) : q.fits := by
  obtain ⟨R,b,_,hr⟩ := h
  have hs (u : Site 6) : site q.A q.X q.B u = R (site p.A p.X p.B u) + b := by
    obtain ⟨i,j⟩ := u
    obtain ⟨hA,hX,hB⟩ := hr i.val (by omega)
    fin_cases j
    · exact hA.symm
    · exact hX.symm
    · exact hB.symm
  have hp (u v : Site 6) (s : ℝ) :
      pos q.A q.X q.B u v s = R (pos p.A p.X p.B u v s) + b := by
    rw [pos, pos, hs, hs, map_add, map_smul, map_smul]
    module
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    rw [hs, hs] at hij
    exact he.injective (R.injective (add_right_cancel hij))
  · intro a c d e s t hac hde had hae hcd hce hu hv hh
    rw [hp, hp] at hh
    exact he.disjoint hac hde had hae hcd hce hu hv (R.injective (add_right_cancel hh))
  · intro a c d s t hac had hcd hu hv hh
    rw [hp, hp] at hh
    exact he.common hac had hcd hu hv (R.injective (add_right_cancel hh))

private theorem end_unique {u t x y : V}
    (hu : ‖u‖^2 = 1) (ht : ‖t‖^2 = 8/3) (hut : ⟪u,t⟫_ℝ = 0)
    (hxy : ‖x‖^2 = ‖y‖^2)
    (hxu : ⟪x,u⟫_ℝ = ⟪y,u⟫_ℝ) (hxt : ⟪x,t⟫_ℝ = ⟪y,t⟫_ℝ)
    (hb : decide (0 < det x u t) = decide (0 < det y u t)) : x = y := by
  have hx := mixed_gram x u t x u t
  have hy := mixed_gram y u t y u t
  have hd := mixed_gram x u t y u t
  simp only [real_inner_self_eq_norm_sq, hu, ht, hut, real_inner_comm x u, real_inner_comm x t,
    real_inner_comm y u, real_inner_comm y t, real_inner_comm u t, hxu, hxt, hxy] at hx hy hd
  have he : det x u t = det y u t := same_of_sign (by rw [sq,sq,hx,hy]) hb
  rw [he] at hd
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real]
  linarith only [hd,hy,hxy]

private theorem arm_sq (p : Pose) (i : ℕ) (hi : i ≤ 6) : ‖p.arm i‖^2 = 1 := by
  rw [arm,norm_sub_rev]
  exact p.ideal.first.rung _ hi

private theorem arm_axis (p : Pose) (i : ℕ) (hi : i ≤ 6) :
    ⟪p.arm i,p.axis⟫_ℝ = -(4/3) := by
  have h : ‖p.arm i + p.axis‖^2 = 1 := by
    rw [axis, ← p.ideal.offset (by decide) i hi, arm, sub_add_sub_cancel, norm_sub_rev]
    exact p.ideal.second.rung _ hi
  rw [norm_add_sq_real] at h
  have ht : ‖p.axis‖^2 = 8/3 := p.ideal.rung 0 (by decide)
  linarith only [h,p.arm_sq i hi,ht]

private theorem arm_first (p : Pose) : ⟪p.arm 0, p.edge 0⟫_ℝ = -(1/3) := by
  have h : ‖p.arm 0 - p.edge 0‖^2 = 8/3 := by
    rw [arm,edge,step,sub_sub_sub_cancel_right,norm_sub_rev]
    exact p.ideal.first.right 0 (by decide)
  rw [norm_sub_sq_real] at h
  have hu : ‖p.edge 0‖^2 = 1 := p.ideal.first.bond 0 (by decide)
  linarith only [h,p.arm_sq 0 (by decide),hu]

private theorem arm_last (p : Pose) : ⟪p.arm 6, p.edge 5⟫_ℝ = 1/3 := by
  have h : ‖p.arm 6 + p.edge 5‖^2 = 8/3 := by
    change ‖p.X 6 - p.A 6 + (p.A 6 - p.A 5)‖^2 = 8/3
    rw [sub_add_sub_cancel,norm_sub_rev]
    exact p.ideal.first.left 5 (by decide)
  rw [norm_add_sq_real] at h
  have hu : ‖p.edge 5‖^2 = 1 := p.ideal.first.bond 5 (by decide)
  linarith only [h,p.arm_sq 6 (by decide),hu]

private theorem read_frame (p : Pose) :
    p.readBit 1 = decide (0 < p.frame.vol) := by
  exact (p.internal 0 (by decide)).trans (p.ideal.turn_sign 0 (by decide))

theorem SameBits.congruent (h : p.SameBits q) : p.Congruent q := by
  let R := p.frame.rotate q.frame
  have hR : ∀ x y z, det (R x) (R y) (R z) = det x y z :=
    p.frame.proper q.frame (by rw [← p.read_frame, ← q.read_frame]; exact h 1 (by decide))
  have ht : R p.axis = q.axis := p.frame.rotate_t q.frame
  have hu (i : ℕ) (hi : i < 6) : R (p.edge i) = q.edge i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => exact p.frame.rotate_u q.frame
      | 1 => exact p.frame.rotate_v q.frame
      | i+2 =>
        have e (j : ℕ) (hj : j < 5) : hand p.A p.X j = hand q.A q.X j :=
          (p.internal j hj).symm.trans ((h (j+1) (by omega)).trans (q.internal j hj))
        change R (step p.A (i+2)) = step q.A (i+2)
        rw [p.ideal.recurrence i hi, q.ideal.recurrence i hi, e i (by omega), e (i+1) (by omega)]
        split
        · rw [map_sub, map_smul]
          exact congrArg₂ (· - ·) (congrArg ((2/3:ℝ) • ·) (ih (i+1) (by omega) (by omega)))
            (ih i (by omega) (by omega))
        · exact ih i (by omega) (by omega)
  let b := q.A 0 - R (p.A 0)
  have ha (i : ℕ) (hi : i ≤ 6) : R (p.A i) + b = q.A i := by
    induction i with
    | zero => unfold b; module
    | succ i ih =>
      have e := hu i hi
      rw [edge,step,map_sub,edge,step] at e
      linear_combination (norm := module) e + ih (by omega)
  have hh (i j : ℕ) (hi : i ≤ 6) (hj : j < 6)
      (he : ⟪p.arm i,p.edge j⟫_ℝ = ⟪q.arm i,q.edge j⟫_ℝ)
      (hs : decide (0 < det (p.arm i) (p.edge j) p.axis) =
            decide (0 < det (q.arm i) (q.edge j) q.axis)) :
      R (p.X i) + b = q.X i := by
    have hx : R (p.arm i) = q.arm i := by
      apply end_unique (u := q.edge j) (t := q.axis) (q.ideal.first.bond j hj)
        (q.ideal.rung 0 (by decide)) (q.ideal.perp (by decide) j hj)
      · rw [R.norm_map, p.arm_sq _ hi, q.arm_sq _ hi]
      · rw [← he, ← hu j hj, R.inner_map_map]
      · rw [q.arm_axis i hi, ← ht, R.inner_map_map, p.arm_axis _ hi]
      · rw [← hs, ← hu j hj, ← ht, hR]
    rw [arm,map_sub,arm] at hx
    linear_combination (norm := module) hx + ha i hi
  refine ⟨R,b,hR,?_⟩
  intro i hi
  refine ⟨ha i hi, ?_, ?_⟩
  · by_cases h0 : i = 0
    · subst i
      exact hh 0 0 hi (by decide) (p.arm_first.trans q.arm_first.symm) (h 0 (by decide))
    by_cases h6 : i = 6
    · subst i
      exact hh 6 5 hi (by decide) (p.arm_last.trans q.arm_last.symm) (h 6 (by decide))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [p.ideal.middle j (by omega), q.ideal.middle j (by omega),
      map_sub, map_sub, map_smul, map_smul, map_sub R (step p.A (j+1))]
    change R (p.A (j+1)) - (1/2:ℝ) • R p.axis -
      (1/2:ℝ) • (R (p.edge (j+1)) - R (p.edge j)) + b = _
    rw [ht,hu (j+1) (by omega),hu j (by omega)]
    unfold axis edge
    linear_combination (norm := module) ha (j+1) hi
  · have e : R (p.A i - p.B i) = q.A i - q.B i := by
      rw [p.ideal.offset (by decide) i hi, q.ideal.offset (by decide) i hi]
      exact ht
    rw [map_sub] at e
    linear_combination (norm := module) ha i hi - e

theorem same_iff_congruent : p.SameBits q ↔ p.Congruent q :=
  ⟨SameBits.congruent, Congruent.bits⟩

assert_kernel_only same_iff_congruent
assert_kernel_only Congruent.fits

end Pose

end

end TetraStereo.Combinatorics.HexagonOrbit
