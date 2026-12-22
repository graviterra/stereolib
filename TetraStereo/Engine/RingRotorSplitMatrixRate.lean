import TetraStereo.Engine.RingRotorSplitMatrixRay

/-! # Subexponential reference decay produces a limiting linear functional -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

variable {S : Model (Fin 2)}

/-- Consecutive squared sizes become asymptotically equal. -/
def Slow (S : Model (Fin 2)) (a : Plane) :=
  Tendsto (fun n => ‖S.P n a‖^2 / ‖S.P (n+1) a‖^2) atTop (𝓝 1)

lemma ratio_envelope {f : ℕ → ℝ} {r d : ℝ}
    (hf : ∀ n, 0 < f n) (hr : 0 < r) (h : d < r)
    (ht : Tendsto (fun n => f (n+1) / f n) atTop (𝓝 d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, f n ≤ C * r^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds h))
  let C := ∑ j ∈ range (N+1), f j / r^j
  have hC (n : ℕ) (hn : n ≤ N) : f n ≤ C * r^n :=
    (div_le_iff₀ (pow_pos hr _)).mp (single_le_sum
      (f := fun i => f i / r^i) (fun i _ => (div_pos (hf i) (pow_pos hr _)).le)
      (mem_range.mpr (Nat.lt_succ_of_le hn)))
  refine ⟨C,sum_nonneg fun i _ => (div_pos (hf i) (pow_pos hr _)).le,?_⟩
  intro n
  induction n with
  | zero => exact hC _ (Nat.zero_le _)
  | succ n ih =>
    rcases le_or_gt N n with hn|hn
    · have hh := (div_lt_iff₀ (hf n)).mp (hN n hn)
      rw [pow_succ',← mul_assoc,mul_comm C r,mul_assoc]
      exact hh.le.trans (mul_le_mul_of_nonneg_left ih hr.le)
    · exact hC _ hn

namespace Planar
variable (H : S.Planar ρ α σ axis) (ha : a ≠ 0) (hs : S.Slow a)
include H ha hs

theorem geometric {r : ℝ} (hr : ρ < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, S.decay ρ a n ≤ C * r^n := by
  have hp := H.positive
  have hn (n : ℕ) := H.nonzero n ha
  refine ratio_envelope
    (fun n => div_pos (pow_pos hp _) (pow_pos (hn n) _)) (hp.trans hr) hr ?_
  unfold Slow at hs
  have ht := hs.const_mul ρ
  rw [mul_one] at ht
  refine ht.congr fun n => ?_
  rw [decay,decay,pow_succ]
  have h₁ := hn n
  have h₂ := hn (n+1)
  field_simp
  rw [pow_succ']

theorem drift_bound (x : Plane) {r : ℝ} (hr : ρ < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, dist (S.slope a n x) (S.slope a (n+1) x) ≤ B * r^n := by
  obtain ⟨C,hC,h⟩ := H.geometric ha hs hr
  have hp := H.positive
  have hq := hp.trans hr
  refine ⟨C*r*(|wedge a x|/ρ), by positivity, fun n => (H.slope_step ha n x).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (h (n+1)) (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

theorem converges (x : Plane) : ∃ l, Tendsto (fun n => S.slope a n x) atTop (𝓝 l) := by
  obtain ⟨r,h₁,h₂⟩ := exists_between H.contract
  obtain ⟨B,_,hb⟩ := H.drift_bound ha hs x h₁
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r B h₂ hb)

theorem functional : ∃ L : Plane →L[ℝ] ℝ,
    L a = 1 ∧ ∀ x, Tendsto (fun n => S.slope a n x) atTop (𝓝 (L x)) := by
  choose l hl using H.converges ha hs
  let f : Plane →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun x y => tendsto_nhds_unique (hl (x+y))
        (by simpa only [slope,map_add,inner_add_right,add_div] using (hl x).add (hl y))
      map_smul' := fun c x => tendsto_nhds_unique (hl (c • x))
        (by simpa only [slope,map_smul,real_inner_smul_right,mul_div_assoc,
          RingHom.id_apply,smul_eq_mul] using (hl x).const_mul c) }
  refine ⟨f.toContinuousLinearMap,?_,hl⟩
  exact tendsto_nhds_unique (hl a) (tendsto_const_nhds.congr (fun n => (H.parallel ha n).symm))

assert_kernel_only functional
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
