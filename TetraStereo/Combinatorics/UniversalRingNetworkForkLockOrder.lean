import TetraStereo.Combinatorics.UniversalRingNetworkForkLock
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The missing bond measures a product of squared displacements

After releasing only the bond between the two moving sites, its squared
length excess has an exact factorization. A rational trial moves both
sites with nonzero velocity while preserving the other ten bonds. The
first discrepancy on the released bond is of order four.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Fork
open HexagonStrip Flex Site Filter Topology

private theorem coordinates (x y : V) :
    ‖x-y‖^2 = (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]

/-- Identity for arbitrary frame widths and separation, with no
constraint on the length of the bond between U and W. -/
theorem axis_residual {A B L : ℝ} {U W : V} (ha : A ≠ 0) (hb : B ≠ 0)
    (uc : ‖U - !₂[0,B,L]‖^2 = B^2 + L^2)
    (ud : ‖U - !₂[0,-B,L]‖^2 = B^2 + L^2)
    (va : ‖W - !₂[A,0,0]‖^2 = A^2 + L^2)
    (vb : ‖W - !₂[-A,0,0]‖^2 = A^2 + L^2) :
    2*L^2*(‖U-W‖^2-L^2) = ‖U - !₂[0,0,0]‖^2 * ‖W - !₂[0,0,L]‖^2 := by
  norm_num [coordinates,Matrix.cons_val_two] at uc ud va vb
  have uy : U 1 = 0 :=
    (mul_eq_zero.mp (show U 1 * B = 0 by linarith only [uc,ud])).resolve_right hb
  have wx : W 0 = 0 :=
    (mul_eq_zero.mp (show W 0 * A = 0 by linarith only [va,vb])).resolve_right ha
  rw [uy] at uc
  rw [wx] at va
  have u2 : ‖U - !₂[0,0,0]‖^2 = 2*L*U 2 := by
    norm_num [coordinates,uy,Matrix.cons_val_two]
    linarith only [uc]
  have w2 : ‖W - !₂[0,0,L]‖^2 = 2*L*(L-W 2) := by
    norm_num [coordinates,wx,Matrix.cons_val_two]
    linarith only [va]
  have excess : ‖U-W‖^2-L^2 = 2*U 2*(L-W 2) := by
    rw [coordinates,uy,wx]
    linarith only [uc,va]
  rw [u2,w2,excess]
  ring

/-- Keep exactly the ten frame and spoke edges. -/
def released (i j : Site) : Prop :=
  Bond i j ∧ ¬ (i = u ∧ j = v) ∧ ¬ (i = v ∧ j = u)

noncomputable def rate (t : ℝ) : Site → V
  | u => !₂[6/(1+t^2),0,6*t/(1+t^2)]
  | v => !₂[0,6/(1+t^2),-6*t/(1+t^2)]
  | _ => 0

noncomputable def trial (t : ℝ) (i : Site) := t • rate t i + base i

theorem trial_zero : trial 0 = base := by
  funext i
  simp [trial]

theorem trial_velocity (i : Site) :
    HasDerivAt (fun t => trial t i) (rate 0 i) 0 := by
  have ct : Continuous (fun t => rate t i) := by
    cases i <;> try exact continuous_const
    all_goals
      simp only [rate]
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro j
      fin_cases j <;> simp <;> fun_prop (disch := intro t; positivity)
  rw [hasDerivAt_iff_tendsto_slope]
  apply ((ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t ≠ 0 := ht
  simp [slope_def_module,trial,inv_smul_smul₀ ne]

theorem trial_both_moving : rate 0 u ≠ 0 ∧ rate 0 v ≠ 0 := by
  constructor
  · intro h
    have e := congrArg (fun x : V => x 0) h
    norm_num [rate] at e
  intro h
  have e := congrArg (fun x : V => x 1) h
  norm_num [rate] at e

theorem trial_injective : ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (trial t) := by
  have ct : ContinuousAt trial 0 := continuousAt_pi.mpr fun i => (trial_velocity i).continuousAt
  apply ct.tendsto.eventually
  rw [trial_zero]
  exact keep_injective base_injective

theorem trial_locked (t : ℝ) : Locked released base (trial t) := by
  have nz : 1 + t^2 ≠ 0 := by positivity
  intro i j h
  cases i <;> cases j <;> simp [released,Bond,edge] at h
  all_goals
    norm_num [table,coordinates,trial,base,rate,Matrix.cons_val_two]
    <;> field_simp <;> ring

theorem trial_residual (t : ℝ) :
    table (trial t) (u,v) - table base (u,v) = 72*t^4/(1+t^2)^2 := by
  have nz : 1 + t^2 ≠ 0 := by positivity
  norm_num [table,coordinates,trial,base,rate,Matrix.cons_val_two]
  field_simp
  ring

theorem trial_order_four :
    Tendsto (fun t => (table (trial t) (u,v) - table base (u,v))/t^4)
      (𝓝[≠] (0:ℝ)) (𝓝 72) := by
  have ct : Continuous (fun t : ℝ => 72/(1+t^2)^2) := by fun_prop (disch := intro t; positivity)
  have lim : Tendsto (fun t : ℝ => 72/(1+t^2)^2) (𝓝[≠] (0:ℝ)) (𝓝 72) := by
    simpa using (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t ≠ 0 := ht
  rw [trial_residual]
  field_simp

assert_kernel_only axis_residual
assert_kernel_only trial_zero
assert_kernel_only trial_velocity
assert_kernel_only trial_both_moving
assert_kernel_only trial_injective
assert_kernel_only trial_locked
assert_kernel_only trial_residual
assert_kernel_only trial_order_four

end TetraStereo.Combinatorics.RingBoundary.Network.Fork
