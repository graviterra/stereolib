import TetraStereo.Combinatorics.UniversalMolFluxDepthRingShellOuter

/-!
# Only the inner edges of the left rail need intersection tests

The right rail is strictly increasing in its projected ordinate.
The two projected rails lie on opposite sides of x = 2 except at
their ends. For a unit profile the two outer edges of the left rail
cannot introduce a crossing, regardless of their depth signs.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
open HexagonStrip
variable {n i j : ℕ} {z : Profile} {s t : ℝ}

private theorem right_y (n i : ℕ) (z : Profile) (s : ℝ) :
    arc (place n z) i true s 1 = (i:ℝ) + s := by
  have h (k : ℕ) : (drawing n k true).2 = k := by unfold drawing; split <;> rfl
  simp [arc,place,lift,h]

private theorem right_x (n i : ℕ) (z : Profile) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    2 ≤ arc (place n z) i true s 0 := by
  simp [arc,place,lift,drawing]
  split_ifs <;> norm_num <;> linarith [hs.1,hs.2]

private theorem opposite (hn : 0 < n) (hi : i < top n)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : arc (place n z) i false s = arc (place n z) j true t) :
    (i:ℝ) + s = (j:ℝ) + t ∧ ((i:ℝ) + s = 0 ∨ (i:ℝ) + s = top n) := by
  have x := right_x n j z ht
  have y := right_y n j z t
  rw [← eq] at x y
  by_cases a : i = 0
  · subst i
    rw [(shell_first_xy hn z s).1] at x
    rw [(shell_first_xy hn z s).2] at y
    have zero : s = 0 := by linarith [hs.1]
    rw [zero] at y ⊢
    exact ⟨by simpa using y,Or.inl (by simp)⟩
  by_cases b : i = 2*n
  · subst i
    rw [(shell_last_xy hn z s).1] at x
    rw [(shell_last_xy hn z s).2] at y
    have one : s = 1 := by linarith [hs.2]
    rw [one] at y ⊢
    constructor
    · push_cast
      linarith
    right
    simp [top]
  have inside : i < 2*n := by unfold top at hi; omega
  rcases shell_inner_xy (by omega) inside z s with ⟨h,_⟩|⟨h,_⟩ <;> linarith [hs.1,hs.2]

theorem shell (hn : 3 ≤ n) (u : units n z)
    (inner : ∀ i j : ℕ, 1 ≤ i → i < 2*n → 1 ≤ j → j < 2*n → ∀ s t : ℝ,
      s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
      arc (place n z) i false s = arc (place n z) j false t →
      (i:ℝ) + s = (j:ℝ) + t) : clear n (place n z) := by
  intro i j hi hj b c s t hs ht eq
  have pos : 0 < n := by omega
  cases b <;> cases c
  · refine ⟨?_,Or.inl rfl⟩
    by_cases a : i = 0
    · subst i
      simpa using shell_opening pos u hj hs ht eq
    by_cases b : i = 2*n
    · subst i
      exact shell_closing pos u hj hs ht eq
    by_cases d : j = 0
    · subst j
      simpa using (shell_opening pos u hi ht hs eq.symm).symm
    by_cases e : j = 2*n
    · subst j
      exact (shell_closing pos u hi ht hs eq.symm).symm
    unfold top at hi hj
    exact inner i j (by omega) (by omega) (by omega) (by omega) s t hs ht eq
  · obtain ⟨same,ends⟩ := opposite pos hi hs ht eq
    exact ⟨same,Or.inr ends⟩
  · obtain ⟨same,ends⟩ := opposite pos hj ht hs eq.symm
    exact ⟨same.symm,Or.inr (same ▸ ends)⟩
  have same := congrArg (fun v : V => v 1) eq
  simp only [right_y] at same
  exact ⟨same,Or.inl rfl⟩

assert_kernel_only shell

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
