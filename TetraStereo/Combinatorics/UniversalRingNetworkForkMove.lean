import TetraStereo.Combinatorics.UniversalRingNetworkFork

/-!
# Both branches of the six-site fork are attained

Each extra site can travel along a radius-three circle while its
counterpart stays fixed at the other midpoint. The two circles lie
in perpendicular planes.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Fork
open HexagonStrip Filter Topology Set Flex Site
noncomputable section

private def X (t : ℝ) := 6*t/(1+t^2)
private def Z (t : ℝ) := 3*(1-t^2)/(1+t^2)

private theorem circle (t : ℝ) : (X t)^2 + (Z t)^2 = 9 := by
  have pos : 1 + t^2 ≠ 0 := by positivity
  unfold X Z
  field_simp
  ring

private theorem positive {t : ℝ} (pos : 0 < t) : 0 < X t := by
  unfold X
  positivity

private theorem slide {i j k : Site} (ji : j ≠ i) (ki : k ≠ i)
    (path : ℝ → V) (ct : Continuous path) (start : path 0 = base i)
    (lock : ∀ t l, Bond i l → ‖path t - base l‖^2 = sq i l)
    (change : ∀ t, 0 < t → ‖path t - base j‖^2 ≠ ‖path t - base k‖^2) :
    ∃ᶠ q in 𝓝 base, Locked Bond base q ∧ table q (i,j) ≠ table q (i,k) ∧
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
  refine ⟨?_,by simpa [f,table,ji,ki] using change t ht,
    fun l h => Function.update_of_ne h _ _⟩
  intro x y h
  by_cases hx : x = i
  · subst x; exact edge' y h
  by_cases hy : y = i
  · subst y
    simpa only [table,norm_sub_rev (f t i) (f t x),norm_sub_rev (base i) (base x)]
      using edge' x (sy _ _ h)
  simp [f,table,hx,hy]

theorem swing_u :
    ∃ᶠ q in 𝓝 base, Locked Bond base q ∧ table q (u,a) ≠ table q (u,b) ∧
      ∀ l, l ≠ u → q l = base l := by
  apply slide (by decide) (by decide) (fun t => !₂[X t,0,3 - Z t])
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro l
    fin_cases l <;> simp [X,Z] <;> fun_prop (disch := intro x; positivity)
  · norm_num [X,Z,base]
  · intro t l h
    cases l <;> simp [Bond,edge] at h <;>
      norm_num [base,sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ] <;>
      linarith only [circle t]
  intro t ht
  norm_num [base,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  linarith only [positive ht]

theorem swing_v :
    ∃ᶠ q in 𝓝 base, Locked Bond base q ∧ table q (v,c) ≠ table q (v,d) ∧
      ∀ l, l ≠ v → q l = base l := by
  apply slide (by decide) (by decide) (fun t => !₂[0,X t,Z t])
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro l
    fin_cases l <;> simp [X,Z] <;> fun_prop (disch := intro x; positivity)
  · norm_num [X,Z,base]
  · intro t l h
    cases l <;> simp [Bond,edge] at h <;>
      norm_num [base,sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ] <;>
      linarith only [circle t]
  intro t ht
  norm_num [base,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  linarith only [positive ht]

theorem move_u :
    ∃ᶠ q in 𝓝 base, Locked Bond base q ∧ table q (u,a) ≠ table q (u,b) :=
  swing_u.mono fun _ h => ⟨h.1,h.2.1⟩

theorem move_v :
    ∃ᶠ q in 𝓝 base, Locked Bond base q ∧ table q (v,c) ≠ table q (v,d) :=
  swing_v.mono fun _ h => ⟨h.1,h.2.1⟩

assert_kernel_only swing_u
assert_kernel_only swing_v
assert_kernel_only move_u
assert_kernel_only move_v

end
end TetraStereo.Combinatorics.RingBoundary.Network.Fork
