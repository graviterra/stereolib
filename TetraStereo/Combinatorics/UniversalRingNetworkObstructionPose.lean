import TetraStereo.Combinatorics.UniversalRingNetworkObstruction

/-!
# Flexible obstructions with every bond of length two

Place the heads at ±1 on the first coordinate axis. A spoke at any
point of the circle of radius √3 in the perpendicular bisector is at
distance two from each head. The rational parameter of spoke zero
varies while all the other spokes stay fixed.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex.Twins
open HexagonStrip Universal.Choice.Orbit Equiv Recover Filter Topology Set
noncomputable section

private def X (t : ℝ) := 2*t/(1+t^2)
private def Y (t : ℝ) := (1-t^2)/(1+t^2)

private theorem circle (t : ℝ) : (X t)^2 + (Y t)^2 = 1 := by
  have pos : 1 + t^2 ≠ 0 := by positivity
  unfold X Y
  field_simp
  ring

private def point (t : ℝ) : V := !₂[0,√3 * X t,√3 * Y t]

private theorem point_injective : Function.Injective point := by
  have root : (√3 : ℝ) ≠ 0 := by positivity
  intro s t h
  have x := congrArg (fun v : V => v 1) h
  have y := congrArg (fun v : V => v 2) h
  change √3 * X s = √3 * X t at x
  change √3 * Y s = √3 * Y t at y
  rw [mul_right_inj' root] at x y
  have recov (u : ℝ) : X u / (1 + Y u) = u := by
    have pos : 1 + u^2 ≠ 0 := by positivity
    have e : 1 + Y u = 2/(1+u^2) := by unfold Y; field_simp; ring
    rw [e]
    unfold X
    field_simp
  exact (recov s).symm.trans (by rw [x,y,recov])

def pose (n : ℕ) (t : ℝ) : Site n → V
  | .inl false => !₂[1,0,0]
  | .inl true => !₂[-1,0,0]
  | .inr i => point (if i.val = 0 then t else i.val)

theorem pose_injective (n : ℕ) : Function.Injective (pose n 0) := by
  rintro (a|i) (b|j) h
  · have e := congrArg (fun v : V => v 0) h
    cases a <;> cases b <;> first | rfl | norm_num [pose] at e
  · have e := congrArg (fun v : V => v 0) h
    cases a <;> norm_num [pose,point] at e
  · have e := congrArg (fun v : V => v 0) h
    cases b <;> norm_num [pose,point] at e
  have e (i : Fin n) : pose n 0 (.inr i) = point i.val := by
    by_cases z : i.val = 0 <;> simp [pose,z]
  rw [e,e] at h
  apply congrArg Sum.inr
  apply Fin.ext
  exact_mod_cast point_injective h

theorem pose_continuous (n : ℕ) : Continuous (pose n) := by
  apply continuous_pi
  rintro (a|i)
  · cases a <;> exact continuous_const
  by_cases h : i.val = 0
  · simp only [pose,h,if_true,point]
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro j
    fin_cases j <;> simp [X,Y] <;> fun_prop (disch := intro x; positivity)
  simp only [pose,h,if_false]
  exact continuous_const

private theorem radial (n : ℕ) (t : ℝ) (a : Bool) (i : Fin n) :
    table (pose n t) (.inl a,.inr i) = 4 := by
  let s : ℝ := if i.val = 0 then t else i.val
  change ‖pose n t (.inl a) - point s‖^2 = 4
  cases a <;>
    norm_num [pose,point,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,
      Real.norm_eq_abs,sq_abs,mul_pow] <;>
    linarith only [circle s]

theorem pose_edges (n : ℕ) (t : ℝ) (fused : Bool) :
    ∀ i j : Site n, Bond fused i j → table (pose n t) (i,j) = 4 := by
  rintro (a|i) (b|j) h
  · cases a <;> cases b <;> simp [Bond,edge] at h <;>
      norm_num [table,pose,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,
        Real.norm_eq_abs,sq_abs]
  · exact radial n t a j
  · simpa only [table,norm_sub_rev (pose n t (.inl b))] using radial n t b i
  exact absurd h (by simp [Bond,edge])

theorem pose_tied (n : ℕ) (t : ℝ) : Tied (pose n t) :=
  fun i => (radial n t false i).trans (radial n t true i).symm

theorem pose_locked (n : ℕ) (t : ℝ) (fused : Bool) :
    Locked (Bond fused) (pose n 0) (pose n t) :=
  fun i j h => (pose_edges n t fused i j h).trans (pose_edges n 0 fused i j h).symm

variable {n : ℕ}

theorem pose_changed (hn : 2 ≤ n) {t : ℝ} (pos : 0 < t) :
    table (pose n t) ≠ table (pose n 0) := by
  let a : Site n := .inr ⟨0,by omega⟩
  let b : Site n := .inr ⟨1,by omega⟩
  have chord (s : ℝ) : table (pose n s) (a,b) = 6 - 6*X s := by
    have x : X 1 = 1 := by norm_num [X]
    have y : Y 1 = 0 := by norm_num [Y]
    norm_num [a,b,table,pose,point,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,
      Real.norm_eq_abs,sq_abs,x,y,mul_pow,← mul_sub_one]
    linarith only [circle s]
  intro e
  have c := congrFun e (a,b)
  rw [chord,chord,show X 0 = 0 by norm_num [X]] at c
  have x : 0 < X t := by unfold X; positivity
  linarith

/-- In every neighbourhood of the reference, realizable tables really
change. At each change the head exchange still acts trivially. -/
theorem flexible (hn : 2 ≤ n) (fused : Bool) :
    ∃ᶠ q in 𝓝 (pose n 0), Function.Injective q ∧ Locked (Bond fused) (pose n 0) q ∧
      table q ∈ cell (table (pose n 0)) ∧ table q ≠ table (pose n 0) ∧
      Preserved (table q) (exchange n) := by
  have lim := (pose_continuous n).tendsto 0
  have changed : ∃ᶠ q in 𝓝 (pose n 0), Locked (Bond fused) (pose n 0) q ∧
      table q ≠ table (pose n 0) ∧ Preserved (table q) (exchange n) := by
    apply lim.frequently
    rw [frequently_iff]
    intro U h
    obtain ⟨t,ht,pos⟩ := ((show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ U from h).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and eventually_mem_nhdsWithin).exists
    exact ⟨t,ht,pose_locked _ _ _,pose_changed hn pos,(pose_tied _ _).preserves⟩
  have near : ∀ᶠ q in 𝓝 (pose n 0), table q ∈ cell (table (pose n 0)) :=
    continuous_table.continuousAt.eventually ((cell_open _).eventually_mem (center _))
  apply (changed.and_eventually ((keep_injective (pose_injective n)).and near)).mono
  exact fun _ h => ⟨h.2.1,h.1.1,h.2.2,h.1.2⟩

assert_kernel_only pose_injective
assert_kernel_only pose_continuous
assert_kernel_only pose_edges
assert_kernel_only pose_tied
assert_kernel_only pose_locked
assert_kernel_only pose_changed
assert_kernel_only flexible

end
end TetraStereo.Combinatorics.RingBoundary.Flex.Twins
