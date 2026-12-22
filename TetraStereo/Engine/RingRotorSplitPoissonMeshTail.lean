import TetraStereo.Engine.RingRotorSplitPoissonMeshIncrement
import TetraStereo.Engine.RingRotorSplitPoissonMeshBound

/-!
# Conditional transform of a suffix delay

On every fixed sign atom the transform of the elapsed time after a grid
index j is unchanged by any further test of the stopped history at j.
The index may be chosen separately for each atom.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {a c d k y z : ℝ} [IsProbabilityMeasure μ]

private theorem Process.increment_cell (P : Process μ ℱ B) (hac : a ≤ c) (hc : 0 < c) (hd : c < d)
    (hk : 0 < k) (he : MeasurableSet[P.history c] E)
    (hy : y = -1 ∨ y = 1) (hz : z = -1 ∨ z = 1)
    (hx : ∀ ω ∈ E, orientation B c ω = y) {v : ℝ}
    (hv : (∫ ω in E, increment B k a c ω ∂μ) = μ.real E * v) :
    (∫ ω in E ∩ {ω | orientation B d ω = z}, increment B k a d ω ∂μ) =
    μ.real (E ∩ {ω | orientation B d ω = z}) * (v * GridWeight.cell k c d y z) := by
  have ha : 0 < 1-(c/d)^2 := sub_pos.mpr (pow_lt_one₀
    (div_pos hc (hc.trans hd)).le ((div_lt_one (hc.trans hd)).mpr hd) (by decide))
  have hb : 0 < 1+(c/d)^2 := by positivity
  rw [P.increment_step hac hc hd hk he hy hz hx,P.plain_step hc hd he hy hz hx,hv]
  have aux (a b : ℝ) (hb : 0 < b) : a/2 * (μ.real E * v) = μ.real E * (b/2) * (v * (a/b)) := by
    field_simp
  rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    norm_num [GridWeight.cell,GridWeight.flip,GridWeight.same] <;>
    (try simp only [← sub_eq_add_neg]) <;> first | exact aux _ _ ha | exact aux _ _ hb


variable {r : ℕ → ℝ}

theorem Process.increment_grid (P : Process μ ℱ B) (hr : StrictMono r)
    (h0 : 0 < r 0) (hk : 0 < k) (u : ℕ → ℝ) (hu : ∀ i, u i = -1 ∨ u i = 1)
    {j n : ℕ} (hjn : j ≤ n) (he : MeasurableSet[P.history (r j)] E) :
    (∫ ω in E ∩ readings B r u n, increment B k (r j) (r n) ω ∂μ) =
    μ.real (E ∩ readings B r u n) * (GridWeight.weight k r u n / GridWeight.weight k r u j) := by
  induction n, hjn using Nat.le_induction with
  | base =>
    have hpos : 0 < GridWeight.weight k r u j :=
      (GridWeight.weight_mem hk h0 (fun i _ => hr (Nat.lt_succ_self i)) u).1
    simp [div_self hpos.ne',increment]
  | succ n hn ih =>
    have ha := hr.monotone hn
    have hl := (P.history_mono ha E he).inter (P.readings_known hr u n)
    have ht := P.increment_cell ha (h0.trans_le (hr.monotone (Nat.zero_le n)))
      (hr (Nat.lt_succ_self n)) hk hl (hu n) (hu (n+1)) (fun _ hw => hw.2 _ le_rfl) ih
    rw [readings_succ,← inter_assoc,ht]
    simp only [GridWeight.weight, Finset.prod_range_succ]
    ring


theorem Process.increment_grid_test (P : Process μ ℱ B) (hr : StrictMono r)
    (h0 : 0 < r 0) (hk : 0 < k) (u : ℕ → ℝ) (hu : ∀ i, u i = -1 ∨ u i = 1)
    {j n : ℕ} (hjn : j ≤ n) {X : Ω → ℝ} (hX : Measurable[P.history (r j)] X)
    (hi : Integrable X μ) :
    (∫ ω in readings B r u n, X ω * increment B k (r j) (r n) ω ∂μ) =
      (∫ ω in readings B r u n, X ω ∂μ) *
        (GridWeight.weight k r u n / GridWeight.weight k r u j) := by
  let A := readings B r u n
  let L := GridWeight.weight k r u n / GridWeight.weight k r u j
  let F := A.indicator (increment B k (r j) (r n))
  let G := A.indicator (fun _ => L)
  have hA : MeasurableSet A := P.history_sub _ _ (P.readings_known hr u n)
  have hf : Integrable F μ := (P.increment_int (hr.monotone hjn) k).indicator hA
  have hg : Integrable G μ := (integrable_const L).indicator hA
  have he : μ[G | P.history (r j)] =ᵐ[μ] μ[F | P.history (r j)] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (P.history_sub _) hf
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro E hE _
    rw [setIntegral_condExp (P.history_sub _) hg hE]
    unfold F G
    rw [setIntegral_indicator hA,setIntegral_indicator hA,setIntegral_const,smul_eq_mul]
    exact (P.increment_grid hr h0 hk u hu hjn hE).symm
  have hx : Integrable (X * F) μ := by
    rw [mul_comm]
    refine hi.bdd_mul hf.aestronglyMeasurable (c := 1) ?_
    filter_upwards [P.path] with ω hω
    by_cases hm : ω ∈ A
    · have ht : time B (r j) ω ≤ time B (r n) ω := hω.hit_mono (hr.monotone hjn)
      rw [Real.norm_eq_abs,show F ω = _ from indicator_of_mem hm _,increment,
        abs_of_pos (exp_pos _),exp_le_one_iff]
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)) (by norm_num))
    · simp [F,hm]
  have hxg : X * G = A.indicator (fun ω => X ω * L) := by
    funext ω
    by_cases hw : ω ∈ A <;> simp [G,hw]
  have hxf : X * F = A.indicator (fun ω => X ω * increment B k (r j) (r n) ω) := by
    funext ω
    by_cases hw : ω ∈ A <;> simp [F,hw]
  have hy : Integrable (X * G) μ := hxg.symm ▸ (hi.mul_const L).indicator hA
  have h₁ := condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable hx hf
  have h₂ := condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable hy hg
  have hw := integral_congr_ae
    (h₁.trans (((EventuallyEq.refl _ X).mul he.symm).trans h₂.symm))
  rw [integral_condExp (P.history_sub _),integral_condExp (P.history_sub _),hxf,hxg,
    integral_indicator hA,integral_indicator hA,integral_mul_const] at hw
  exact hw

assert_kernel_only Process.increment_grid_test

end TetraStereo.Engine.RingSaddle.Wiener
end
