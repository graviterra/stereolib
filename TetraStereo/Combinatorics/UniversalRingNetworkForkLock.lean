import TetraStereo.Combinatorics.UniversalRingNetworkFork

/-!
# Why the two symmetry losses cannot coexist in a single placement

Register the complete four-site frame by one ambient isometry. Each
remaining site lies on a circle, and their common bond factors the
remaining compatibility condition into two branches. The calculation
holds at all placements and for arbitrary nonzero frame half-widths.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Fork
open HexagonStrip Flex UniversalStereo.Path Site

private theorem squared (x y : V) :
    ‖x-y‖^2 = (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]

/-- The two radii may be imposed using arbitrary nonzero transverse
half-widths A and B. The final product is the entire coupling. -/
theorem axis_factor {A B L : ℝ} {U W : V} (ha : A ≠ 0) (hb : B ≠ 0)
    (uc : ‖U - !₂[0,B,L]‖^2 = B^2 + L^2)
    (ud : ‖U - !₂[0,-B,L]‖^2 = B^2 + L^2)
    (va : ‖W - !₂[A,0,0]‖^2 = A^2 + L^2)
    (vb : ‖W - !₂[-A,0,0]‖^2 = A^2 + L^2)
    (uv : ‖U-W‖^2 = L^2) :
    U 1 = 0 ∧ W 0 = 0 ∧ (U 0)^2 + (U 2-L)^2 = L^2 ∧
      (W 1)^2 + (W 2)^2 = L^2 ∧ U 2 * (W 2-L) = 0 := by
  norm_num [squared,Matrix.cons_val_two] at uc ud va vb uv
  have uy : U 1 = 0 :=
    (mul_eq_zero.mp (show U 1 * B = 0 by linarith only [uc,ud])).resolve_right hb
  have wx : W 0 = 0 :=
    (mul_eq_zero.mp (show W 0 * A = 0 by linarith only [va,vb])).resolve_right ha
  rw [uy] at uc
  rw [wx] at va
  rw [uy,wx] at uv
  exact ⟨uy,wx,by linarith only [uc],by linarith only [va],by linarith only [uc,va,uv]⟩

/-- One of the two circle sites must coincide with its reference position. -/
theorem axis_lock {A B L : ℝ} {U W : V} (ha : A ≠ 0) (hb : B ≠ 0)
    (uc : ‖U - !₂[0,B,L]‖^2 = B^2 + L^2)
    (ud : ‖U - !₂[0,-B,L]‖^2 = B^2 + L^2)
    (va : ‖W - !₂[A,0,0]‖^2 = A^2 + L^2)
    (vb : ‖W - !₂[-A,0,0]‖^2 = A^2 + L^2)
    (uv : ‖U-W‖^2 = L^2) :
    U = !₂[0,0,0] ∨ W = !₂[0,0,L] := by
  obtain ⟨uy,wx,cu,cv,fact⟩ := axis_factor ha hb uc ud va vb uv
  rcases mul_eq_zero.mp fact with uz|wz
  · rw [uz] at cu
    have ux : U 0 = 0 := sq_eq_zero_iff.mp (by linarith only [cu])
    left
    ext i
    fin_cases i <;> simp [ux,uy,uz,Matrix.cons_val_two]
  have e := sub_eq_zero.mp wz
  rw [e] at cv
  have wy : W 1 = 0 := sq_eq_zero_iff.mp (by linarith only [cv])
  right
  ext i
  fin_cases i <;> simp [wx,wy,e,Matrix.cons_val_two]

/-- The same isometry aligns the whole frame and at least one of its
opposite-edge midpoints. No injectivity or proximity hypothesis enters. -/
theorem fork_registration {q : Site → V} (h : Locked Bond base q) :
    ∃ T : Motion, T (q a) = base a ∧ T (q b) = base b ∧ T (q c) = base c ∧
      T (q d) = base d ∧ (T (q u) = base u ∨ T (q v) = base v) := by
  let frame : Fin 4 → Site := ![a,b,c,d]
  have complete : ∀ i j, i ≠ j → Bond (frame i) (frame j) := by unfold frame; decide
  have same : ∀ i j, ‖q (frame i)-q (frame j)‖^2 =
      ‖base (frame i)-base (frame j)‖^2 := by
    intro i j
    by_cases e : i = j
    · simp [e]
    exact h _ _ (complete i j e)
  obtain ⟨T,fix⟩ := (motion_iff (p := q ∘ frame) (q := base ∘ frame)).mp same
  have ta : T (q a) = base a := fix 0
  have tb : T (q b) = base b := fix 1
  have tc : T (q c) = base c := fix 2
  have td : T (q d) = base d := fix 3
  have length (i j : Site) (e : Bond i j) : ‖T (q i)-T (q j)‖^2 = sq i j := by
    rw [← dist_eq_norm,T.dist_eq,dist_eq_norm]
    exact (h i j e).trans (base_sq i j)
  refine ⟨T,ta,tb,tc,td,?_⟩
  apply axis_lock (A := 1) (B := 2) (L := 3) (by norm_num) (by norm_num)
  · have eq := length u c rfl
    rw [tc] at eq
    exact eq.trans (by norm_num [sq])
  · have eq := length u d rfl
    rw [td] at eq
    exact eq.trans (by norm_num [sq])
  · have eq := length v a rfl
    rw [ta] at eq
    exact eq.trans (by norm_num [sq])
  · have eq := length v b rfl
    rw [tb] at eq
    exact eq.trans (by norm_num [sq])
  exact (length u v rfl).trans (by norm_num [sq])

theorem fork_lock {q : Site → V} (h : Locked Bond base q) :
    table q (u,a) = table q (u,b) ∨ table q (v,c) = table q (v,d) := by
  obtain ⟨T,ta,tb,tc,td,e⟩ := fork_registration h
  have transport (i j : Site) (hi : T (q i) = base i) (hj : T (q j) = base j) :
      table q (i,j) = sq i j := by
    rw [← base_sq]
    simp only [table,← hi,← hj,← dist_eq_norm,T.dist_eq]
  rcases e with tu|tv
  · exact Or.inl ((transport _ _ tu ta).trans (transport _ _ tu tb).symm)
  exact Or.inr ((transport _ _ tv tc).trans (transport _ _ tv td).symm)

assert_kernel_only axis_factor
assert_kernel_only axis_lock
assert_kernel_only fork_registration
assert_kernel_only fork_lock

end TetraStereo.Combinatorics.RingBoundary.Network.Fork
