import TetraStereo.Combinatorics.HexagonStripGrid

/-!
# Exact metric and determinant checks for the two outer releases

The grid implements both endpoint omissions of the five-hand pattern.
Integer squared norms and signed determinants are certified in the kernel
and transferred to the common Euclidean geometry by one positive scaling.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

private def minus (p q : Grid) : Grid :=
  (p.1-q.1, p.2.1-q.2.1, p.2.2-q.2.2)

private def squared (p q : Grid) : ℤ :=
  let v := minus p q
  v.1^2 + v.2.1^2 + v.2.2^2

private def volume (p q r : Grid) : ℤ :=
  p.1 * (q.2.1 * r.2.2 - q.2.2 * r.2.1) +
  p.2.1 * (q.2.2 * r.1 - q.1 * r.2.2) +
  p.2.2 * (q.1 * r.2.1 - q.2.1 * r.1)

private def gridHand (r i : ℕ) : Bool :=
  let f := gridAt r
  let p := f (i+1) 0
  decide (0 < volume (minus (f i 0) p) (minus (f (i+2) 0) p) (minus (f (i+1) 1) p))

set_option maxHeartbeats 2000000 in
private theorem tables : ∀ k : Fin 2,
    let r := 4*k.val
    let f := gridAt r
    (∀ s : Fin 2,
      let j : Fin 3 := if s.val=0 then 0 else 2
      (∀ i : Fin 7, squared (f i j) (f i 1) = 19683) ∧
      (∀ i : Fin 6, squared (f (i.val+1) j) (f i j) = 19683) ∧
      (∀ i : Fin 6, squared (f i j) (f (i.val+1) 1) = 52488) ∧
      (∀ i : Fin 6, squared (f (i.val+1) j) (f i 1) = 52488) ∧
      (∀ i : Fin 5, squared (f (i.val+2) j) (f i j) = 52488)) ∧
    (∀ i : Fin 7, squared (f i 0) (f i 2) = 52488) ∧
    (∀ i : Fin 5, i.val ≠ r → gridHand r i = decide (1 ≤ i.val ∧ i.val ≤ 3)) := by
  decide +kernel

private theorem lift_minus (p q : Grid) :
    liftGrid p - liftGrid q = liftGrid (minus p q) := by
  ext i
  fin_cases i <;> norm_num [liftGrid,minus] <;> ring

private theorem component3 (x y z : ℝ) : ![x,y,z] (2 : Fin 3) = z := rfl

private theorem lift_sq (p q : Grid) :
    ‖liftGrid p - liftGrid q‖ ^ 2 = (squared p q : ℝ) / 19683 := by
  rw [lift_minus, EuclideanSpace.norm_sq_eq]
  norm_num [liftGrid, Fin.sum_univ_three, component3, Real.norm_eq_abs, sq_abs, mul_pow, sc_sq, squared]
  ring

private theorem unit_of_grid {p q : Grid} (h : squared p q = 19683) :
    ‖liftGrid p - liftGrid q‖ ^ 2 = 1 := by
  rw [lift_sq, h]
  norm_num

private theorem span_of_grid {p q : Grid} (h : squared p q = 52488) :
    ‖liftGrid p - liftGrid q‖ ^ 2 = 8/3 := by
  rw [lift_sq, h]
  norm_num

private theorem grid_turn (r i : ℕ) : hand (outerA r) (outerX r) i = gridHand r i := by
  have hd (p q t : Grid) :
      det (liftGrid p) (liftGrid q) (liftGrid t) = sc^3 * volume p q t := by
    norm_num [det, volume, liftGrid, component3]
    ring
  unfold hand outerA outerX gridHand
  simp only [lift_minus, hd, mul_pos_iff_of_pos_left (pow_pos sc_pos 3),
    Int.cast_pos]

private theorem grid_rail (k : Fin 2) (s : Fin 2) :
    Rail 6 (fun i => liftGrid (gridAt (4*k.val) i (if s.val=0 then 0 else 2)))
      (outerX (4*k.val)) := by
  obtain ⟨a,b,c,d,e⟩ := (tables k).1 s
  refine ⟨fun i hi => unit_of_grid (a ⟨i,by omega⟩),
    fun i hi => unit_of_grid (b ⟨i,hi⟩),
    fun i hi => span_of_grid (c ⟨i,hi⟩),
    fun i hi => span_of_grid (d ⟨i,hi⟩),
    fun i hi => span_of_grid (e ⟨i,by omega⟩)⟩

/-- Releasing either outer hand admits all metric and handedness constraints. -/
theorem outer_metric (r : ℕ) (hr : r = 0 ∨ r = 4) :
    Ideal 6 (outerA r) (outerX r) (outerB r) ∧
    ∀ i : ℕ, i < 5 → i ≠ r →
      hand (outerA r) (outerX r) i = decide (1 ≤ i ∧ i ≤ 3) := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin 2, r = 4*k.val := by
    rcases hr with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨_,h,hm⟩ := tables k
  refine ⟨⟨grid_rail k 0,grid_rail k 1,fun i hi => span_of_grid (h ⟨i, by omega⟩)⟩, ?_⟩
  intro i hi hne
  exact (grid_turn _ i).trans (hm ⟨i,hi⟩ hne)

set_option maxHeartbeats 4000000 in
private theorem outer_squared : ∀ k : Fin 2,
    ∀ (i j : Fin 7) (x y : Fin 3), (i,x) ≠ (j,y) →
      243 ≤ squared (outer (4*k.val) (i,x)) (outer (4*k.val) (j,y)) := by
  decide +kernel

/-- Even the two end repairs keep all distinct atoms at least a ninth
of a bond apart. This is an exact mathematical threshold, not a steric model. -/
theorem outer_clear (r : ℕ) (hr : r = 0 ∨ r = 4) (u v : Site 6) (hne : u ≠ v) :
    1/9 ≤ ‖site (outerA r) (outerX r) (outerB r) u -
      site (outerA r) (outerX r) (outerB r) v‖ := by
  obtain ⟨k,rfl⟩ : ∃ k : Fin 2, r = 4*k.val := by
    rcases hr with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  rw [site_outer, site_outer]
  have h : (243:ℝ) ≤ (squared (outer (4*k.val) u) (outer (4*k.val) v) : ℝ) := by
    exact_mod_cast outer_squared k u.1 v.1 u.2 v.2 hne
  have hs := lift_sq (outer (4*k.val) u) (outer (4*k.val) v)
  nlinarith only [h, hs, norm_nonneg (liftGrid (outer (4*k.val) u) -
    liftGrid (outer (4*k.val) v))]

assert_kernel_only outer_metric
assert_kernel_only outer_clear

end

end TetraStereo.Combinatorics.HexagonStrip
