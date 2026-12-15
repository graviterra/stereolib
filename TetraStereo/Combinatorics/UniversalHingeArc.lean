import TetraStereo.Combinatorics.UniversalHingeArcGeometry

/-!
# Attaining clearance among all six junctions of the subdivided K₃,₃

Use the full bridge span interval until h reaches R/2. After that point
hold h = R/2 to balance the shortest cross and within-part separations.
The upper squared span of four is excluded because it would straighten
the corresponding bridge. The clearance is imposed on junctions only.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Tolerance
open HexagonStrip

theorem arc_witness {δ : ℚ} {R h : ℝ} (pos : 0 < h) (small : 2*h ≤ R)
    (lo : 8/3-2*(δ:ℝ) ≤ R^2-h^2) (hi : R^2 ≤ 8/3+2*(δ:ℝ)) (cap : R^2 < 4) :
    ∃ p, Linkage.Drawing (biclique.map (tol δ)) p ∧
      ∀ i j, i ≠ j → 2*R*h-h^2 ≤ ‖p i-p j‖^2 := by
  let x := Real.sqrt (2*R*h-2*h^2)
  have hx : x^2 = 2*R*h-2*h^2 :=
    Real.sq_sqrt (by linarith [mul_le_mul_of_nonneg_right small pos.le,sq_nonneg h])
  have c : 0 < 2*R*h-h^2 := by
    linarith [mul_le_mul_of_nonneg_right small pos.le,sq_pos_of_pos pos]
  have sep := arc_pairwise hx pos small
  have inject : Function.Injective (arc R h x) := by
    intro i j e
    by_contra ne
    have z := c.trans_le (sep i j ne)
    rw [e,sub_self,norm_zero] at z
    norm_num at z
  refine ⟨arc R h x,(Linkage.drawing_iff _ _).mpr ⟨inject,?_⟩,sep⟩
  intro f hf
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hf
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b⟩ := arc_range hx i j
  have ne : (false,i) ≠ (true,j) := by simp
  exact (span_iff δ _ _).mpr ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (inject.ne ne)),
    by simp only; nlinarith only [b,cap],lo.trans a,b.trans hi⟩

theorem arc_clearance (δ : ℚ) (pos : 0 < δ) (cap : δ ≤ 4/21) :
    ∃ p, Linkage.Drawing (biclique.map (tol δ)) p ∧
      ∀ i j, i ≠ j → 4*Real.sqrt ((8/3+2*(δ:ℝ))*δ)-4*(δ:ℝ) ≤ ‖p i-p j‖^2 := by
  have d : (0:ℝ) < δ := by exact_mod_cast pos
  have b : (δ:ℝ) ≤ ((4/21:ℚ):ℝ) := Rat.cast_le.mpr cap
  push_cast at b
  let R := Real.sqrt (8/3+2*(δ:ℝ))
  let h := 2*Real.sqrt (δ:ℝ)
  have r : R^2 = 8/3+2*(δ:ℝ) := Real.sq_sqrt (by positivity)
  have s : h^2 = 4*(δ:ℝ) := by unfold h; rw [mul_pow,Real.sq_sqrt d.le]; ring
  have sr : 2*h ≤ R := by nlinarith [show 0 ≤ R from Real.sqrt_nonneg _]
  have eq : 4*Real.sqrt ((8/3+2*(δ:ℝ))*δ)-4*(δ:ℝ) = 2*R*h-h^2 := by
    rw [Real.sqrt_mul (by positivity),s]
    unfold R h
    ring
  rw [eq]
  exact arc_witness (by unfold h; positivity) sr (by linarith) r.le (by linarith)

private theorem half {δ : ℚ} {u : ℝ} (pos : 0 < u)
    (lo : 8/3-2*(δ:ℝ) ≤ 3*u/4) (hi : u ≤ 8/3+2*(δ:ℝ)) (cap : u < 4) :
    ∃ p, Linkage.Drawing (biclique.map (tol δ)) p ∧
      ∀ i j, i ≠ j → 3*u/4 ≤ ‖p i-p j‖^2 := by
  let R := Real.sqrt u
  have r : R^2 = u := Real.sq_sqrt pos.le
  have eq : 3*u/4 = 2*R*(R/2)-(R/2)^2 := by linarith
  rw [eq]
  exact arc_witness (R:=R) (by unfold R; positivity) (by linarith) (by linarith)
    (r.le.trans hi) (r.trans_lt cap)

theorem arc_saturated (δ : ℚ) (lo : 4/21 ≤ δ) (hi : δ < 2/3) :
    ∃ p, Linkage.Drawing (biclique.map (tol δ)) p ∧
      ∀ i j, i ≠ j → 3*(8/3+2*(δ:ℝ))/4 ≤ ‖p i-p j‖^2 := by
  have a : ((4/21:ℚ):ℝ) ≤ (δ:ℝ) := Rat.cast_le.mpr lo
  have b : (δ:ℝ) < ((2/3:ℚ):ℝ) := Rat.cast_lt.mpr hi
  push_cast at a b
  exact half (by linarith) (by linarith) le_rfl (by linarith)

theorem arc_open (δ : ℚ) (lo : 2/3 ≤ δ) (c : ℝ) (lt : c < 3) :
    ∃ p, Linkage.Drawing (biclique.map (tol δ)) p ∧
      ∀ i j, i ≠ j → c ≤ ‖p i-p j‖^2 := by
  have a : ((2/3:ℚ):ℝ) ≤ (δ:ℝ) := Rat.cast_le.mpr lo
  push_cast at a
  let u := max 3 (4*c/3)
  have b : 3 ≤ u := le_max_left _ _
  have d : 4*c/3 ≤ u := le_max_right _ _
  have cap : u < 4 := max_lt (by norm_num) (by linarith)
  obtain ⟨p,fit,sep⟩ := half (δ:=δ) (by linarith) (by linarith) (by linarith) cap
  exact ⟨p,fit,fun i j ne => (show c ≤ 3*u/4 by linarith).trans (sep i j ne)⟩

assert_kernel_only arc_witness
assert_kernel_only arc_clearance
assert_kernel_only arc_saturated
assert_kernel_only arc_open
end TetraStereo.Combinatorics.Universal.Hinge.Tolerance
