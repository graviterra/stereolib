import TetraStereo.Engine.RingRotorSplitMatrixRotAtoms

/-! # Finite corrected prefixes share a measure class for all launches -/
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


def residual (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ)
    (q r : Record (Fin 2)) (n : ℕ) := line H L n (q n) - line H L n (r n)

def sample (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ)
    (x : Phase (Fin 2)) (m : ℕ) (w : Bath (Fin 2) × Bath (Fin 2)) :=
  ∑ n ∈ range m, residual H L (S.positions x w.1) (D.output S x w) n

variable {C : ℝ} (F : Regular S C)

include F in
lemma line_meas (n : ℕ) : Measurable (line H L n) := by
  have hh : LipschitzWith ⟨C,F.pos.le⟩ (S.cell n) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa only [dist_eq_norm] using F.upper n x y
  exact (H.inverseRow L (n+1)).continuous.measurable.comp hh.continuous.measurable

include F in
lemma sample_meas (x : Phase (Fin 2)) (m : ℕ) : Measurable (D.sample H L x m) := by
  apply Finset.measurable_fun_sum
  intro n _
  have hl := line_meas (H:=H) (L:=L) F n
  exact (hl.comp ((measurable_pi_apply n).comp ((S.measurable_positions x).comp measurable_fst))).sub
    (hl.comp ((measurable_pi_apply n).comp (D.output_meas x)))

def truncate (m : ℕ) (d : Bath (Fin 2)) (j : Fin 2 × ℕ) := if j.2 < m then d j else 0

theorem sample_replay (x y : Phase (Fin 2)) (m : ℕ) (w z : Bath (Fin 2)) :
    D.sample H L x m (w,z) = D.sample H L y m (truncate m (S.shift x y)+w,z) := by
  apply sum_congr rfl
  intro n hn
  have he : S.positions x w n = S.positions y (truncate m (S.shift x y)+w) n := by
    rw [S.replay x y]
    exact congrArg Prod.fst (causal (S:=S) y (n+1) _ _ (fun i k hk => by
      simp [truncate,show k < m from hk.trans_le (mem_range.mp hn)]))
  have hr : D.output S x (w,z) n =
      D.output S y (truncate m (S.shift x y)+w,z) n := by
    simp only [output,report,Split.Storage.Device.sensor,he]
  simp only [residual,he,hr]

variable {κ : ℝ} {s : ℕ → ℝ} [IsProbabilityMeasure μ] (hμ : Admits μ κ s)

include F hμ in
theorem sample_transfer (x y : Phase (Fin 2)) (m : ℕ) :
    (bath μ).map (D.sample H L x m) ≪ (bath μ).map (D.sample H L y m) := by
  let d := truncate m (S.shift x y)
  have he : μ.map (fun w => d+w) ≪ μ := by
    apply hμ
    intro j
    rw [← summable_nat_add_iff m]
    simp [d,truncate,Power.cost]
  have ha := he.prod (Measure.AbsolutelyContinuous.rfl (μ := Split.Storage.Device.draws (Fin 2)))
  have hm : Measurable (fun w => d+w) := by fun_prop
  have hr := Measure.map_prod_map μ (Split.Storage.Device.draws (Fin 2)) hm measurable_id
  rw [Measure.map_id] at hr
  rw [hr] at ha
  have hc := ha.map (D.sample_meas (H:=H) (L:=L) F y m)
  rw [Measure.map_map (D.sample_meas F y m) (hm.prodMap measurable_id)] at hc
  rw [show D.sample H L x m = D.sample H L y m ∘ Prod.map (fun w => d+w) id from
    funext fun w => D.sample_replay x y m w.1 w.2]
  exact hc

assert_kernel_only sample_replay
assert_kernel_only sample_transfer
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
