import TetraStereo.Combinatorics.UniversalNoiseHexReconstruct
import TetraStereo.Combinatorics.UniversalNoiseHexCases
import TetraStereo.Combinatorics.UniversalOrbitHingeClearance

/-!
# Sharp clearance for an equilateral equiangular hexagon

Opposite vertices project a distance q−1 along the bond between them.
At two nonincident edges the two cross distances of two steps each
compensate for both interpolation errors. The resulting lower bound on
squared separation is min(1,(q−1)²). It is attained at every allowed
q > 1, by the boat below q = 2 and at ordinary bonded sites above.
This concerns straight centerline segments, with no atomic radii.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip Set UniversalStereo
open scoped InnerProductSpace
noncomputable section

variable {q s t : ℝ} {p : Fin 6 → V} {i k : Fin 6}

theorem Cycle.chord (h : Cycle q p) (i : Fin 6) :
    (q-1)^2 ≤ ‖p i-p (i+3)‖^2 := by
  have quad (A B C D : V) :
      2*⟪A-D,B-C⟫_ℝ = ‖A-C‖^2+‖B-D‖^2-‖A-B‖^2-‖C-D‖^2 := by
    simp only [norm_sub_sq_real,inner_sub_right,inner_sub_left,real_inner_comm]
    ring
  have e := quad (p i) (p (i+1)) (p (i+2)) (p (i+3))
  have cd := (h (i+2)).1
  have bd := (h (i+1)).2
  have bc := (h (i+1)).1
  rw [add_assoc,show (2:Fin 6)+1 = 3 by decide] at cd
  rw [add_assoc,show (1:Fin 6)+2 = 3 by decide] at bd
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at bc
  rw [(h i).2,bd,(h i).1,cd] at e
  have proj : ⟪p i-p (i+3),p (i+1)-p (i+2)⟫_ℝ = q-1 := by linarith only [e]
  have le := abs_real_inner_le_norm (p i-p (i+3)) (p (i+1)-p (i+2))
  have g := pow_le_pow_left₀ (abs_nonneg _) le 2
  rwa [proj,sq_abs,mul_pow,bc,mul_one] at g

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B C D : E} {L : ℝ}

private theorem mix (ab : ‖A-B‖^2 = 1) (P : E) (r : ℝ) :
    ‖A+r • (B-A)-P‖^2 = (1-r)*‖A-P‖^2+r*‖B-P‖^2-r*(1-r) := by
  rw [show A+r • (B-A)-P = (A-P)+r • (B-A) by module,
    show B-P = (A-P)+(B-A) by module,norm_add_sq_real,norm_add_sq_real,
    real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_rev B A,ab]
  ring

/-- Crossed endpoint bounds control the two interpolations simultaneously. -/
theorem cross_gap (ab : ‖A-B‖^2 = 1) (cd : ‖C-D‖^2 = 1)
    (ac : L ≤ ‖A-C‖^2) (bd : L ≤ ‖B-D‖^2)
    (ad : L+1 ≤ ‖A-D‖^2) (bc : L+1 ≤ ‖B-C‖^2)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    L+(s-t)^2 ≤ ‖A+s • (B-A) - (C+t • (D-C))‖^2 := by
  rw [norm_sub_rev,mix cd,norm_sub_rev C,norm_sub_rev D,mix ab,mix ab]
  have su := sub_nonneg.mpr hs.2
  have tu := sub_nonneg.mpr ht.2
  linarith only [mul_le_mul_of_nonneg_left ac (mul_nonneg su tu),
    mul_le_mul_of_nonneg_left bd (mul_nonneg hs.1 ht.1),
    mul_le_mul_of_nonneg_left ad (mul_nonneg su ht.1),
    mul_le_mul_of_nonneg_left bc (mul_nonneg hs.1 tu)]
end

private theorem two_hop (lo : 1 < q) : min 1 ((q-1)^2)+1 ≤ q := by
  rcases le_total 2 q with h|h
  · linarith only [h,min_le_left (1:ℝ) ((q-1)^2)]
  linarith only [mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr h),
    min_le_right (1:ℝ) ((q-1)^2)]

private theorem pair (h : Cycle q p) (lo : 1 < q) (i : Fin 6)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    min 1 ((q-1)^2) ≤
      ‖p i+s • (p (i+1)-p i) - (p (i+2)+t • (p (i+2+1)-p (i+2)))‖^2 := by
  have e : p i+s • (p (i+1)-p i) = p (i+1)+(1-s) • (p i-p (i+1)) := by module
  have ab := (h i).1
  rw [norm_sub_rev] at ab
  have ac := (h (i+1)).1
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide] at ac
  have ad := (h (i+1)).2
  rw [show ∀ j : Fin 6, j+1+2 = j+2+1 by decide] at ad
  have bd := h.chord i
  rw [show ∀ j : Fin 6, j+3 = j+2+1 by decide] at bd
  have hs' : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  rw [e]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (cross_gap ab (h (i+2)).1
    ((min_le_left _ _).trans ac.ge) ((min_le_right _ _).trans bd)
    ((two_hop lo).trans ad.ge) ((two_hop lo).trans (h i).2.ge) hs' ht)

theorem Cycle.gap (h : Cycle q p) (lo : 1 < q) (ik : i ≠ k) (il : i ≠ k+1) (jk : i+1 ≠ k)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    min 1 ((q-1)^2) ≤ ‖p i+s • (p (i+1)-p i) - (p k+t • (p (k+1)-p k))‖^2 := by
  have cases : ∀ a b : Fin 6, a ≠ b → a ≠ b+1 → a+1 ≠ b →
      b=a+2 ∨ a=b+2 ∨ b=a+3 := by decide
  rcases cases i k ik il jk with rfl|rfl|rfl
  · exact pair h lo i hs ht
  · rw [norm_sub_rev]
    exact pair h lo k ht hs
  have bd := h.chord (i+1)
  rw [show ∀ j : Fin 6, j+1+3 = j+3+1 by decide] at bd
  have bc := (h (i+1)).2
  rw [add_assoc,show (1:Fin 6)+2 = 3 by decide] at bc
  have ad := (h (i+3+1)).2
  rw [show ∀ j : Fin 6, j+3+1+2 = j by decide,norm_sub_rev] at ad
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (cross_gap (h i).1 (h (i+3)).1
    ((min_le_right _ _).trans (h.chord i)) ((min_le_right _ _).trans bd)
    ((two_hop lo).trans ad.ge) ((two_hop lo).trans bc.ge) hs ht)

theorem Cycle.separated (h : Cycle q p) (lo : 1 < q)
    (ik : i ≠ k) (il : i ≠ k+1) (jk : i+1 ≠ k) :
    Separated (p i) (p (i+1)) (p k) (p (k+1)) := by
  intro s t hs ht e
  have g := h.gap lo ik il jk hs ht
  rw [e,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at g
  exact (lt_min zero_lt_one (sq_pos_of_pos (sub_pos.mpr lo))).not_ge g

theorem Cycle.corner (h : Cycle q p) (lo : 1 < q) (i : Fin 6)
    (e : p i+s • (p (i+1)-p i) = p (i+1)+t • (p (i+1+1)-p (i+1))) :
    s = 1 ∧ t = 0 := by
  refine Choice.Orbit.Hinge.adjacent (h i).1 (by rw [norm_sub_rev]; exact (h (i+1)).1) ?_ e
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide,(h i).2]
  exact ⟨lo.le,h.frame.angle_bound⟩

theorem Cycle.distances (h : Cycle q p) (lo : 1 < q) (ik : i ≠ k) :
    min 1 ((q-1)^2) ≤ ‖p i-p k‖^2 := by
  by_cases il : i = k+1
  · rw [il,norm_sub_rev,(h k).1]
    exact min_le_left _ _
  by_cases jk : i+1 = k
  · rw [← jk,(h i).1]
    exact min_le_left _ _
  have hz : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  simpa only [zero_smul,add_zero] using h.gap lo ik il jk hz hz

/-- In each individual conformation, the bond length is a lower bound for
distances between disjoint bonds precisely for bond angles at least 90°. -/
theorem Cycle.unit_gap_iff (h : Cycle q p) :
    (∀ (i k : Fin 6) (s t : ℝ), i ≠ k → i ≠ k+1 → i+1 ≠ k →
      s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
      1 ≤ ‖p i+s • (p (i+1)-p i) - (p k+t • (p (k+1)-p k))‖^2) ↔ 2 ≤ q := by
  constructor
  · intro all
    by_contra! small
    have pos : 0 ≤ q := (h 0).2 ▸ sq_nonneg _
    have j := all 0 2 (q/2) 0 (by decide) (by decide) (by decide)
      ⟨by linarith,by linarith⟩ ⟨le_rfl,zero_le_one⟩
    rw [zero_smul,add_zero,mix (h 0).1] at j
    have eq : ‖p 0-p 2‖^2 = q := (h 0).2
    have one : ‖p (0+1)-p 2‖^2 = 1 := (h 1).1
    rw [eq,one] at j
    linarith only [j,sq_pos_of_pos (sub_pos.mpr small)]
  intro large i k s t ik il jk hs ht
  have g := h.gap (by linarith) ik il jk hs ht
  rwa [min_eq_left (by nlinarith only [large] : 1 ≤ (q-1)^2)] at g

/-- The uniform bound is an actual minimum over conformations, edge
pairs, and segment parameters, with explicit witnesses for both regimes. -/
theorem gap_attained (lo : 1 < q) (hi : q ≤ 3) :
    ∃ (p : Fin 6 → V) (i k : Fin 6) (s t : ℝ), Cycle q p ∧ i ≠ k ∧ i ≠ k+1 ∧ i+1 ≠ k ∧
      s ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 ∧
      ‖p i+s • (p (i+1)-p i) - (p k+t • (p (k+1)-p k))‖^2 = min 1 ((q-1)^2) := by
  have hz : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  rcases le_or_gt 2 q with large|small
  · have f : Feasible q (q+1) (q+1) (q+1) := ⟨hi,.inl ⟨rfl,rfl,rfl⟩⟩
    obtain ⟨h,_⟩ := f.realizes lo
    refine ⟨_,0,2,1,0,h,by decide,by decide,by decide,⟨zero_le_one,le_rfl⟩,hz,?_⟩
    rw [one_smul,add_sub_cancel,zero_smul,add_zero,
      min_eq_left (by nlinarith only [large] : 1 ≤ (q-1)^2)]
    exact (h 1).1
  obtain ⟨m,u,h,_,_,c⟩ := boat lo (by linarith only [small])
  refine ⟨ring m u,2,5,0,0,Frame.cycle h,by decide,by decide,by decide,hz,hz,?_⟩
  rw [zero_smul,zero_smul,add_zero,add_zero,
    min_eq_right (by nlinarith only [lo,small] : (q-1)^2 ≤ 1)]
  exact (congrFun (obs_ring m u) 2).trans c

assert_kernel_only Cycle.chord
assert_kernel_only cross_gap
assert_kernel_only Cycle.gap
assert_kernel_only Cycle.separated
assert_kernel_only Cycle.corner
assert_kernel_only Cycle.distances
assert_kernel_only Cycle.unit_gap_iff
assert_kernel_only gap_attained
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
