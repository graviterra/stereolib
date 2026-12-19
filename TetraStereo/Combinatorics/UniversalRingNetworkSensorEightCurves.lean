import TetraStereo.Combinatorics.UniversalRingNetworkSensorEight
import TetraStereo.Combinatorics.UniversalRingNetworkSensorAnalyticPrime
import TetraStereo.Combinatorics.UniversalRingNetworkEightResidual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Two analytic circle parameterizations cover the locked braced framework
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorEight
open HexagonStrip Filter Topology Set Equiv Recover Flex Sensor Eight Eight.Site
open SensorAnalytic
noncomputable section

def swing (k : Bool) (t : ℝ) : Site → V
  | u => if k then !₂[3 * Real.sin t,0,3 - 3 * Real.cos t] else base u
  | v => if k then base v else !₂[0,3 * Real.sin t,3 * Real.cos t]
  | i => base i

theorem swing_base (k : Bool) : swing k 0 = base := by
  funext i
  cases k <;> cases i <;> simp [swing,base]

theorem swing_locked (k : Bool) (t : ℝ) : Locked Bond base (swing k t) := by
  intro i j z
  cases k <;> cases i <;> cases j <;> try rfl
  all_goals try exact absurd z (by decide)
  all_goals
    norm_num [table,swing,base,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Matrix.cons_val_two]
    linarith only [Real.sin_sq_add_cos_sq t]

theorem swing_chart (k : Bool) : Chart univ (fun t => table (swing k t)) := by
  apply cartesian isOpen_univ isPreconnected_univ
  intro i j
  have c : AnalyticOnNhd ℝ (fun _ : ℝ => (3:ℝ)) univ := analyticOnNhd_const
  have a := c.mul Real.analyticOnNhd_cos
  have b := c.mul Real.analyticOnNhd_sin
  cases k <;> cases i <;> fin_cases j <;>
    simp [swing,base,Matrix.cons_val_two] <;>
    first | exact analyticOnNhd_const | exact a | exact b | exact c.sub a

theorem swing_tends (k : Bool) : Tendsto (swing k) (𝓝 0) (𝓝 base) := by
  have c : Continuous (swing k) := by
    apply continuous_pi
    intro i
    cases k <;> cases i <;> try exact continuous_const
    all_goals
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro j
      fin_cases j <;> simp [Matrix.cons_val_two] <;> fun_prop
  simpa only [swing_base] using c.tendsto 0

private theorem circle {x z : ℝ} (m : x^2 + z^2 = 9) :
    ∃ t, x = 3 * Real.sin t ∧ z = 3 * Real.cos t := by
  have zz : -1 ≤ z/3 ∧ z/3 ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]
  let t := Real.arccos (z/3)
  have c : z = 3 * Real.cos t := by rw [show Real.cos t = z/3 from Real.cos_arccos zz.1 zz.2]; ring
  have s : x^2 = (3 * Real.sin t)^2 := by
    rw [c] at m
    linarith only [m,Real.sin_sq_add_cos_sq t]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with v|v
  · exact ⟨t,v,c⟩
  exact ⟨-t,by rw [Real.sin_neg,mul_neg]; exact v,by rw [Real.cos_neg]; exact c⟩

theorem cover {q : Site → V} (lock : Locked Bond base q) (inj : Function.Injective q) :
    ∃ k t, table q = table (swing k t) := by
  obtain ⟨T,fix,_,_,e⟩ := measurement_registration
    (q := q) (fun i j h => lock i j h.1) inj
  rw [lock u v (by decide),base_sq] at e
  have p : T (q u) = base u ∨ T (q v) = base v := by
    have zero : ‖T (q u)-base u‖^2 * ‖T (q v)-base v‖^2 = 0 := by
      rw [← e]
      norm_num [Eight.sq]
    simpa [sub_eq_zero] using zero
  have spoke (i j : Site) (bnd : Bond i j) (ju : j ≠ u) (jv : j ≠ v) :
      ‖T (q i)-base j‖^2 = sq i j := by
    rw [← fix _ ju jv,← dist_eq_norm,T.dist_eq,dist_eq_norm]
    exact (lock i j bnd).trans (base_sq i j)
  have matchTable (k : Bool) (t : ℝ) (eu : T (q u) = swing k t u)
      (ev : T (q v) = swing k t v) : table q = table (swing k t) := by
    have eq (i : Site) : T (q i) = swing k t i := by
      cases i <;> first | exact eu | exact ev | exact fix _ (by decide) (by decide)
    funext ⟨i,j⟩
    simp only [table,← eq i,← eq j,← dist_eq_norm,T.dist_eq]
  rcases p with s|s
  · have fa := spoke v a (by decide) (by decide) (by decide)
    have fb := spoke v b (by decide) (by decide) (by decide)
    norm_num [Eight.sq,base,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Matrix.cons_val_two] at fa fb
    have z : T (q v) 0 = 0 := by linarith only [fa,fb]
    rw [z] at fa
    obtain ⟨t,l,m⟩ := circle (x := T (q v) 1) (z := T (q v) 2) (by linarith only [fa])
    refine ⟨false,t,matchTable false t s ?_⟩
    ext i
    fin_cases i <;> assumption
  have fc := spoke u c (by decide) (by decide) (by decide)
  have fd := spoke u d (by decide) (by decide) (by decide)
  norm_num [Eight.sq,base,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Matrix.cons_val_two] at fc fd
  have z : T (q u) 1 = 0 := by linarith only [fc,fd]
  rw [z] at fc
  obtain ⟨t,l,m⟩ := circle (x := T (q u) 0) (z := 3 - T (q u) 2) (by linarith only [fc])
  have n : T (q u) 2 = 3 - 3 * Real.cos t := by linarith only [m]
  refine ⟨true,t,matchTable true t ?_ s⟩
  ext i
  fin_cases i <;> assumption

assert_kernel_only swing_base
assert_kernel_only swing_locked
assert_kernel_only swing_chart
assert_kernel_only swing_tends
assert_kernel_only cover

end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorEight

