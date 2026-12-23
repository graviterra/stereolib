import TetraStereo.Engine.RingRotorSplitHarvestShifts

/-! # Reach a rounded middle half from every prefix and every offset -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
open GaussianBound
open Split.Storage (unpack refresh refresh_meas nearest nearest_meas white_row)
open Split.Storage.Device (resample putRow put_meas earned waiting wait_eq waiting_meas spending
  close_grid mass cube cube_spending)

variable {μ : Measure (Bath (Fin 2))} [IsProbabilityMeasure μ]

variable (D : Panel) {S : Model (Fin 2)} {ρ α σ h W p : ℝ} {axis : ℕ → Plane}

def middle (S : Model (Fin 2)) (x : Phase (Fin 2)) (n : ℕ) :=
  {w : Bath (Fin 2) | ∀ i, |S.positions x w n i -
    nearest (D.origin n i) (D.radius n) (S.positions x w n i)| ≤ D.radius n / 2}

theorem middle_meas (x : Phase (Fin 2)) (n : ℕ) : MeasurableSet (D.middle S x n) := by
  rw [middle,setOf_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hp : Measurable (fun w => S.positions x w n i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp
      ((measurable_pi_apply n).comp (S.measurable_positions x))
  exact measurableSet_le (hp.sub ((nearest_meas _ _).comp hp)).abs measurable_const

theorem middle_past (x : Phase (Fin 2)) (n w q j) (hj : j < n) :
    w ∈ D.middle S x j ↔ putRow n (w,q) ∈ D.middle S x j := by
  have he : S.positions x w j = S.positions x (putRow n (w,q)) j := by
    exact congrArg Prod.fst (causal (S := S) x (j+1) _ _
      (fun _ k hk => by simp [putRow,show k ≠ n by omega]))
  simp only [middle,mem_setOf,he]

theorem middle_reach (x : Phase (Fin 2)) {n : ℕ} (hr : 0 < D.radius n)
    (w : Bath (Fin 2)) (z q : Fin 2 → ℝ) :
    ∃ b : Fin 2 → Bool, putRow n (w,D.nudge S n b + q + z) ∈ D.middle S x n := by
  let w' := putRow n (w,q+z)
  choose b hb using fun i => close_grid (a := D.origin n i) (x := S.positions x w' n i) hr
  have he : putRow n (w,D.nudge S n b + q + z) = poke S n (D.target n b) + w' := by
    funext j
    by_cases hj : j.2 = n <;> simp [putRow,w',nudge,poke,hj,add_assoc]
  refine ⟨b,?_⟩
  rw [he]
  intro i
  rw [poke_position,PiLp.add_apply]
  exact hb i

variable (H : S.Planar ρ α σ axis) (hh : 0 < h)
  (hB : ∀ n v, (S.B (n+1)).symm v = h⁻¹ • (v + S.R (n+1) v))
  (hW : ∀ n, D.radius n ≤ W)
include H hh hB hW

theorem middle_spending (hR : Refill μ) (x : Phase (Fin 2)) {s : ℕ → ℝ}
    (hs : ∀ n, 0 ≤ s n) (hd : ¬ Summable s)
    (ht : ∀ n, 0 < s n → 0 < n ∧ 0 < D.radius n) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᵐ w ∂μ, ∃ n, B < earned (D.middle S x) s n w := by
  apply hR.spend hs hd (D.middle_meas x) (D.middle_past x)
    (β := (1 / (Fintype.card (Fin 2 → Bool) : ℝ))^2 / Real.exp ((h⁻¹*(4*W)/σ)^2))
    (by positivity) _ hb
  intro n hn w z
  obtain ⟨hn',hr⟩ := ht n hn
  cases n with
  | zero => exact (lt_irrefl _ hn').elim
  | succ j =>
    have hm : Measurable (fun q => putRow (j+1) (w,q+z)) :=
      (put_meas _).comp (measurable_const.prodMk (measurable_id.add_const _))
    exact mass one_pos univ _ (by simp) (hm (D.middle_meas x _))
      _ (D.nudge_bound H hh hB hW j) (fun q _ => D.middle_reach x hr w z q)

assert_kernel_only middle_spending
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
