import TetraStereo.Combinatorics.HexagonOrbitPose
import TetraStereo.Combinatorics.HexagonEnumeration
import TetraStereo.Combinatorics.HexagonReleaseEdges

/-!
# An integer spatial lift of the seven-turn table

The integral basis change (x,y,z) ↦ (x−4y, x+2y−z, x+2y+z) puts
the two rails at signed levels z = ±4374, with the middle sites at z = 0.
Its columns are orthogonal. Scaling by 1/(4374 √3) gives physical coordinates.
All 128 words are checked for the exact local distances and seven signs,
without yet requiring an embedding.
-/

namespace TetraStereo.Combinatorics.HexagonOrbit

open TetraStereo.Combinatorics.HexagonStrip
open TetraStereo.Combinatorics.HexagonEnumeration

def cart (p : Point) (z : ℤ) : Grid :=
  (p.1 - 4*p.2, p.1 + 2*p.2 - z, p.1 + 2*p.2 + z)

def raw (m i : ℕ) (j : Fin 3) : Grid :=
  let p := (place m).getD i ((0,0),(0,0))
  if j = 0 then cart p.1 D else if j = 1 then cart p.2 0 else cart p.1 (-D)

def grid (m : ℕ) (i : Site 6) : Grid := raw m i.1 i.2

private def diff (p q : Grid) : Grid :=
  (p.1-q.1, p.2.1-q.2.1, p.2.2-q.2.2)

private def squared (p q : Grid) : ℤ :=
  let v := diff p q
  v.1^2 + v.2.1^2 + v.2.2^2

private def volume (p q r : Grid) : ℤ :=
  p.1 * (q.2.1 * r.2.2 - q.2.2 * r.2.1) +
  p.2.1 * (q.2.2 * r.1 - q.1 * r.2.2) +
  p.2.2 * (q.1 * r.2.1 - q.2.1 * r.1)

private def gridRead (m j : ℕ) : Bool :=
  let f := raw m
  let T := diff (f 0 0) (f 0 2)
  let v := if j = 0 then
      volume (diff (f 0 1) (f 0 0)) (diff (f 1 0) (f 0 0)) T
    else if j = 6 then
      volume (diff (f 6 1) (f 6 0)) (diff (f 6 0) (f 5 0)) T
    else
      let p := f j 0
      volume (diff (f (j-1) 0) p) (diff (f (j+1) 0) p) (diff (f j 1) p)
  decide (0 < v)

set_option maxHeartbeats 24000000 in
private theorem tables : ∀ k : Fin 128,
    let f := raw k
    (∀ s : Fin 2,
      let j : Fin 3 := if s.val=0 then 0 else 2
      (∀ i : Fin 7, squared (f i j) (f i 1) = 57395628) ∧
      (∀ i : Fin 6, squared (f (i.val+1) j) (f i j) = 57395628) ∧
      (∀ i : Fin 6, squared (f i j) (f (i.val+1) 1) = 153055008) ∧
      (∀ i : Fin 6, squared (f (i.val+1) j) (f i 1) = 153055008) ∧
      (∀ i : Fin 5, squared (f (i.val+2) j) (f i j) = 153055008)) ∧
    (∀ i : Fin 7, squared (f i 0) (f i 2) = 153055008) ∧
    (∀ i : Fin 7, gridRead k i = turn k i) := by
  decide +kernel

noncomputable section

def scale : ℝ := Real.sqrt (1 / 57395628)

theorem scale_pos : 0 < scale := Real.sqrt_pos.mpr (by norm_num)

theorem scale_sq : scale ^ 2 = 1 / 57395628 := Real.sq_sqrt (by norm_num)

def lift (p : Grid) : V := !₂[scale * p.1, scale * p.2.1, scale * p.2.2]

def row (k : Fin 128) (j : Fin 3) (i : ℕ) : V := lift (raw k i j)

private theorem lift_diff (p q : Grid) :
    lift p - lift q = lift (diff p q) := by
  ext i
  fin_cases i <;> norm_num [lift,diff] <;> ring

private theorem third (x y z : ℝ) : ![x,y,z] (2 : Fin 3) = z := rfl

private theorem lift_sq (p q : Grid) :
    ‖lift p - lift q‖ ^ 2 = (squared p q : ℝ) / 57395628 := by
  rw [lift_diff, EuclideanSpace.norm_sq_eq]
  norm_num [lift, Fin.sum_univ_three, third, Real.norm_eq_abs, sq_abs, mul_pow, scale_sq, squared]
  ring

private theorem unit_of_grid {p q : Grid} (h : squared p q = 57395628) :
    ‖lift p - lift q‖ ^ 2 = 1 := by
  rw [lift_sq, h]
  norm_num

private theorem span_of_grid {p q : Grid} (h : squared p q = 153055008) :
    ‖lift p - lift q‖ ^ 2 = 8/3 := by
  rw [lift_sq, h]
  norm_num

private theorem grid_rail (k : Fin 128) (s : Fin 2) :
    Rail 6 (row k (if s.val=0 then 0 else 2)) (row k 1) := by
  obtain ⟨a,b,c,d,e⟩ := (tables k).1 s
  refine ⟨fun i hi => unit_of_grid (a ⟨i,by omega⟩),
    fun i hi => unit_of_grid (b ⟨i,hi⟩),
    fun i hi => span_of_grid (c ⟨i,hi⟩),
    fun i hi => span_of_grid (d ⟨i,hi⟩),
    fun i hi => span_of_grid (e ⟨i,by omega⟩)⟩

/-- A local ideal placement for every sign choice, possibly self-intersecting. -/
def sample (m : Fin 128) : Pose where
  A := row m 0
  X := row m 1
  B := row m 2
  ideal := ⟨grid_rail m 0,grid_rail m 1,
    fun i hi => span_of_grid ((tables m).2.1 ⟨i,by omega⟩)⟩

theorem sample_site (m : Fin 128) (i : Site 6) :
    site (sample m).A (sample m).X (sample m).B i = lift (grid m i) := by
  obtain ⟨i,j⟩ := i
  fin_cases j <;> rfl

private theorem lifted_det (p q t : Grid) :
    det (lift p) (lift q) (lift t) = scale^3 * volume p q t := by
  norm_num [det, volume, lift, third]
  ring

theorem sample_bit (m : Fin 128) (j : ℕ) (hj : j < 7) :
    (sample m).readBit j = turn m j := by
  refine Eq.trans ?_ ((tables m).2.2 ⟨j,hj⟩)
  by_cases h0 : j = 0
  · subst j
    simp only [gridRead, Pose.readBit, if_true, Pose.arm, Pose.edge, Pose.axis, step, sample,
      row, lift_diff, lifted_det, mul_pos_iff_of_pos_left (pow_pos scale_pos 3), Int.cast_pos]
  by_cases h6 : j = 6
  · subst j
    simp only [gridRead, Pose.readBit, if_true, if_neg (by decide : 6 ≠ 0), Pose.arm, Pose.edge,
      Pose.axis, step, sample, row, lift_diff, lifted_det,
      mul_pos_iff_of_pos_left (pow_pos scale_pos 3), Int.cast_pos]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [(sample m).internal i (by omega)]
  simp only [gridRead, if_neg h0, if_neg h6, Nat.succ_sub_one, hand, sample, row, lift_diff,
    lifted_det, mul_pos_iff_of_pos_left (pow_pos scale_pos 3), Int.cast_pos]

assert_kernel_only sample_bit
assert_kernel_only sample_site

end

end TetraStereo.Combinatorics.HexagonOrbit
