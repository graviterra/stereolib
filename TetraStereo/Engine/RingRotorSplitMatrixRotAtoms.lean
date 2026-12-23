import TetraStereo.Engine.RingRotorSplitMatrixRotSeparate
import TetraStereo.Engine.RingRotorSplitStorageMixed

/-! # Open-cell membership for the actual rotating measurement laws -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)


theorem causal (x : Phase (Fin 2)) (n : ℕ) (w v : Bath (Fin 2))
    (h : ∀ i k, k < n → w (i,k) = v (i,k)) : S.orbit x w n = S.orbit x v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : kick w n = kick v n :=
      congrArg (WithLp.toLp 2) (funext fun i => h i n (Nat.lt_succ_self _))
    rw [orbit,orbit,he,ih (fun i k hk => h i k (Nat.lt_succ_of_lt hk))]

def poke (S : Model (Fin 2)) (n : ℕ) (v : Plane) (j : Fin 2 × ℕ) : ℝ :=
  if j.2 = n then (S.noise n).symm ((S.B n).symm v) j.1 else 0

theorem poke_position (x : Phase (Fin 2)) (n : ℕ) (v : Plane) (w : Bath (Fin 2)) :
    S.positions x (poke S n v + w) n = S.positions x w n + v := by
  have he := causal (S:=S) x n (poke S n v + w) w
    (fun i k hk => by simp [poke,hk.ne])
  have h : kick (poke S n v + w) n = (S.noise n).symm ((S.B n).symm v) + kick w n := by
    ext i
    simp [kick,poke]
  rw [positions,positions,orbit,orbit,he,h]
  simp only [step,increment,map_add,ContinuousLinearEquiv.apply_symm_apply]
  abel

variable {κ : ℝ} {s : ℕ → ℝ} [IsProbabilityMeasure μ] (hμ : Admits μ κ s)
include hμ

theorem diffuse (x : Phase (Fin 2)) (n : ℕ) (i : Fin 2) (t : ℝ) :
    ∀ᵐ w ∂μ, S.positions x w n i ≠ t := by
  let f := fun w => S.positions x w n i
  have hm : Measurable f := (EuclideanSpace.proj i).continuous.measurable.comp
    ((measurable_pi_apply n).comp (S.measurable_positions x))
  have hc := Measure.countable_meas_level_set_pos (μ:=μ) hm
  obtain ⟨u,hu⟩ := (hc.ae_notMem (volume : Measure ℝ)).exists
  have hz : μ {w | f w = u} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hu)
  let v : Plane := WithLp.toLp 2 (fun _ => u-t)
  have he : μ.map (fun w => poke S n v + w) ≪ μ := by
    apply hμ
    intro j
    rw [← summable_nat_add_iff (n+1)]
    have hn (m : ℕ) : m + (n+1) ≠ n := by omega
    simp [poke,hn,Power.cost]
  have hz' := he hz
  rw [Measure.map_apply (by fun_prop) (measurableSet_eq_fun hm measurable_const)] at hz'
  rw [ae_iff]
  apply measure_mono_null _ hz'
  intro w hw
  have ht : S.positions x w n i = t := not_not.mp hw
  change S.positions x (poke S n v + w) n i = u
  rw [poke_position,PiLp.add_apply,ht]
  change t+(u-t) = u
  ring

open Split.Storage (lattice)

theorem actual (x : Phase (Fin 2)) : D.Interior S μ x := by
  have h₁ : ∀ᵐ w ∂bath μ, ∀ n i k,
      S.positions x w.1 n i ≠ lattice (D.origin n i) (D.radius n) k - D.radius n :=
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr fun n => ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun _ => diffuse hμ x n i _)
  have h₂ : ∀ᵐ w ∂bath μ, ∀ n i, w.2 (i,n) ∈ Set.Ioo (-(1/2):ℝ) (1/2) :=
    Measure.quasiMeasurePreserving_snd.ae Split.Storage.Device.interior_draws
  filter_upwards [h₁,h₂] with w hw hz n
  exact D.cell_mem (fun j => (S.positions x w.1 j).ofLp) w.2 n (hw n) (hz n)

assert_kernel_only poke_position
assert_kernel_only diffuse
assert_kernel_only actual
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
