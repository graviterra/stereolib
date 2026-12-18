import TetraStereo.Combinatorics.UniversalMolResonancePhaseShiftAux

/-! # Zero-field levels below the scalar singlet

In the cone `x, y ≥ 0` and `z > 0`, block 0 supplies the singlet at `A`.
Only blocks 2 and 7 can reach a lower singlet or triplet energy, respectively.
The root tests below retain every equality, even when a root is repeated.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

private theorem scalar (M : Matrix (Fin 1) (Fin 1) ℝ) (E : ℝ) :
    Mode M E ↔ E = M 0 0 := by
  rw [mode_iff_det, Matrix.det_fin_one]
  simp [sub_eq_zero]
  exact eq_comm

private theorem mode0 (x y z s : ℝ) :
    Mode (matrices x y z 0) (A x y z - s) ↔ s = 0 := by
  rw [scalar]
  norm_num [A,matrices,cx,cy,cz]
  constructor <;> intro h <;> linarith only [h]

private theorem mode2 (x y z s : ℝ) :
    Mode (matrices x y z 2) (A x y z - s) ↔ P x y z s = 0 := by
  change Mode (n := 3) (matrices x y z 2) _ ↔ _
  rw [mode_iff_det,← det_P]
  rfl

private theorem mode6 (x y z s : ℝ) (hx : 0 ≤ x) (hz : 0 < z) (hs : 0 ≤ s) :
    ¬ Mode (matrices x y z 6) (A x y z - s) := by
  change ¬ Mode (n := 2) (matrices x y z 6) _
  rw [mode_iff_det,Matrix.det_fin_two]
  norm_num [A,matrices,cx,cy,cz,Matrix.one_apply]
  intro h
  linarith only [h,sq_nonneg s,mul_nonneg hs hx,mul_nonneg hs hz.le,
    mul_nonneg hx hz.le,sq_pos_of_pos hz]

private theorem mode7 (x y z s : ℝ) :
    Mode (matrices x y z 7) (A x y z - s) ↔ Q x y z s = 0 := by
  change Mode (n := 4) (matrices x y z 7) _ ↔ _
  rw [mode_iff_det,← det_Q]
  rfl

theorem singlet (x y z s : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hz : 0 < z) (hs : 0 ≤ s) :
    A x y z - s ∈ energies (matrices x y z) 0 ↔ s = 0 ∨ P x y z s = 0 := by
  constructor
  · rintro ⟨k,hk,mode⟩
    have blocks : ∀ k, spin k = 0 → k = 0 ∨ k = 1 ∨ k = 2 := by decide +kernel
    rcases blocks k hk with rfl | rfl | rfl
    · exact Or.inl ((mode0 x y z s).mp mode)
    · rw [scalar] at mode
      norm_num [A,matrices,cx,cy,cz] at mode
      linarith only [mode,hz,hs]
    exact Or.inr ((mode2 x y z s).mp mode)
  · rintro (h | h)
    · exact ⟨0,rfl,(mode0 x y z s).mpr h⟩
    exact ⟨2,rfl,(mode2 x y z s).mpr h⟩

theorem triplet (x y z s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) (hs : 0 ≤ s) :
    A x y z - s ∈ energies (matrices x y z) 1 ↔ Q x y z s = 0 := by
  refine ⟨?_,fun h => ⟨7,rfl,(mode7 x y z s).mpr h⟩⟩
  rintro ⟨k,hk,mode⟩
  have blocks : ∀ k, spin k = 1 → k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 :=
    by decide +kernel
  rcases blocks k hk with rfl | rfl | rfl | rfl | rfl
  · rw [scalar] at mode
    norm_num [A,matrices,cx,cy,cz] at mode
    linarith
  · rw [scalar] at mode
    norm_num [A,matrices,cx,cy,cz] at mode
    linarith
  · rw [scalar] at mode
    norm_num [A,matrices,cx,cy,cz] at mode
    linarith
  · exact (mode6 x y z s hx hz hs mode).elim
  exact (mode7 x y z s).mp mode

theorem low_zero_le_A (x y z : ℝ) : low x y z 0 ≤ A x y z := by
  have h := (mode0 x y z 0).mpr rfl
  rw [sub_zero] at h
  exact (bottom_isLeast (matrices x y z) 0).2 ⟨0,rfl,h⟩

theorem low_zero_le (x y z s : ℝ) (h : P x y z s = 0) : low x y z 0 ≤ A x y z - s :=
  (bottom_isLeast (matrices x y z) 0).2 ⟨2,rfl,(mode2 x y z s).mpr h⟩

theorem low_one_le (x y z s : ℝ) (h : Q x y z s = 0) : low x y z 1 ≤ A x y z - s :=
  (bottom_isLeast (matrices x y z) 1).2 ⟨7,rfl,(mode7 x y z s).mpr h⟩

theorem low_zero_root (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) :
    A x y z - low x y z 0 = 0 ∨ P x y z (A x y z - low x y z 0) = 0 := by
  apply (singlet x y z _ hx hy hz (sub_nonneg.mpr (low_zero_le_A x y z))).mp
  rw [sub_sub_cancel]
  exact (bottom_isLeast (matrices x y z) 0).1

theorem low_one_root (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z)
    (h : low x y z 1 ≤ A x y z) : Q x y z (A x y z - low x y z 1) = 0 := by
  apply (triplet x y z _ hx hy hz (sub_nonneg.mpr h)).mp
  rw [sub_sub_cancel]
  exact (bottom_isLeast (matrices x y z) 1).1

theorem le_low_zero (x y z s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) (hs : 0 ≤ s) :
    A x y z - s ≤ low x y z 0 ↔ ∀ u, s < u → P x y z u ≠ 0 := by
  constructor
  · intro h u hu hp
    linarith only [h,hu,low_zero_le x y z u hp]
  · intro h
    by_contra! lt
    have hu : s < A x y z - low x y z 0 := by linarith only [lt]
    rcases low_zero_root x y z hx hy hz with h0 | hp
    · linarith only [h0,hs,hu]
    exact h _ hu hp

theorem le_low_one (x y z s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) (hs : 0 ≤ s) :
    A x y z - s ≤ low x y z 1 ↔ ∀ u, s < u → Q x y z u ≠ 0 := by
  constructor
  · intro h u hu hq
    linarith only [h,hu,low_one_le x y z u hq]
  · intro h
    by_contra! lt
    have hu : s < A x y z - low x y z 1 := by linarith only [lt]
    exact h _ hu (low_one_root x y z hx hy hz (sub_nonneg.mp (hs.trans hu.le)))

assert_kernel_only singlet
assert_kernel_only triplet
assert_kernel_only low_zero_le_A
assert_kernel_only low_zero_le
assert_kernel_only low_one_le
assert_kernel_only low_zero_root
assert_kernel_only low_one_root
assert_kernel_only le_low_zero
assert_kernel_only le_low_one
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
