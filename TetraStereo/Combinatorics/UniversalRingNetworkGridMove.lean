import TetraStereo.Combinatorics.UniversalRingNetworkGrid

/-! # Each line reversal can individually be broken by rotating one point -/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Grid
open HexagonStrip Filter Topology Set Flex Site
noncomputable section

private def C (t : ℝ) := (1-t^2)/(1+t^2)
private def S (t : ℝ) := 2*t/(1+t^2)

private theorem circle (t : ℝ) : (C t)^2 + (S t)^2 = 1 := by
  have pos : 1 + t^2 ≠ 0 := by positivity
  unfold C S
  field_simp
  ring

private theorem positive {t : ℝ} (pos : 0 < t) : 0 < S t ∧ C t ≤ 1 := by
  unfold S C
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg t])⟩

private theorem slide {i j : Site} (ji : j ≠ i)
    (path : ℝ → V) (ct : Continuous path) (start : path 0 = base i)
    (lock : ∀ t l, Bond i l → ‖path t - base l‖^2 = sq i l)
    (change : ∀ t, 0 < t → ‖path t - base j‖^2 ≠ (sq i j : ℝ)) :
    ∃ᶠ q in 𝓝 base, Locked Bond base q ∧ table q (i,j) ≠ table base (i,j) ∧
      ∀ l, l ≠ i → q l = base l := by
  have sy : ∀ x y, Bond x y → Bond y x := by decide
  have ir : ∀ x, ¬Bond x x := by decide
  let f (t : ℝ) := Function.update base i (path t)
  have cont : Continuous f := continuous_const.update i ct
  have lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 base) := by
    have z : f 0 = base := by simp [f,start]
    simpa only [z] using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply lim.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  have edge' (l : Site) (h : Bond i l) : table (f t) (i,l) = table base (i,l) := by
    have ne : l ≠ i := by rintro rfl; exact ir _ h
    rw [base_sq]
    simpa [f,table,ne] using lock t l h
  refine ⟨?_,by rw [base_sq]; simpa [f,table,ji] using change t ht,
    fun l h => Function.update_of_ne h _ _⟩
  intro x y h
  by_cases hx : x = i
  · subst x; exact edge' y h
  by_cases hy : y = i
  · subst y
    simpa only [table,norm_sub_rev (f t i) (f t x),norm_sub_rev (base i) (base x)]
      using edge' x (sy _ _ h)
  simp [f,table,hx,hy]


theorem move_u :
    ∃ᶠ q in 𝓝 base, Locked Bond base q ∧ table q (u,a) ≠ table q (r,b) := by
  apply (slide (i := u) (j := a)  (by decide)
    (fun t => !₂[4*C t + 8*S t,0,8 + 4*S t - 8*C t]) ?_ ?_ ?_ ?_).mono
  · rintro q ⟨l,h,f⟩
    refine ⟨l,fun e => h (e.trans ?_)⟩
    have same : table q (r,b) = table base (r,b) := by
      simp only [table,f r (by decide),f b (by decide)]
    rw [same,base_sq,base_sq]; rfl
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro l
    fin_cases l <;> simp [C,S] <;> fun_prop (disch := intro x; positivity)
  · norm_num [C,S,base]
  · intro t l h
    cases l <;> simp [Bond,edge,side] at h <;>
      norm_num [base,sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ] <;>
      linarith only [circle t]
  intro t ht
  norm_num [base,sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  linarith only [circle t,(positive ht).1,(positive ht).2]

theorem move_v :
    ∃ᶠ q in 𝓝 base, Locked Bond base q ∧ table q (v,c) ≠ table q (s,d) := by
  apply (slide (i := v) (j := c)  (by decide)
    (fun t => !₂[0,7*C t + 8*S t,8*C t - 7*S t]) ?_ ?_ ?_ ?_).mono
  · rintro q ⟨l,h,f⟩
    refine ⟨l,fun e => h (e.trans ?_)⟩
    have same : table q (s,d) = table base (s,d) := by
      simp only [table,f s (by decide),f d (by decide)]
    rw [same,base_sq,base_sq]; rfl
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro l
    fin_cases l <;> simp [C,S] <;> fun_prop (disch := intro x; positivity)
  · norm_num [C,S,base]
  · intro t l h
    cases l <;> simp [Bond,edge,side] at h <;>
      norm_num [base,sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ] <;>
      linarith only [circle t]
  intro t ht
  norm_num [base,sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  linarith only [circle t,(positive ht).1,(positive ht).2]

assert_kernel_only move_u
assert_kernel_only move_v

end
end TetraStereo.Combinatorics.RingBoundary.Network.Grid
