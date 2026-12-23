import TetraStereo.Engine.RingRotorSplitBiasNewVNet

/-! # Summing the packing bound over all energy shells -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Pointwise

variable {s : ι → ℝ} {b : ι → E →L[ℝ] ℝ}

variable [FiniteDimensional ℝ E]

theorem shell_series (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => P.growth d n * exp (c-c*n)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (P.κ⁻¹*d)
  let A := (3*(128:ℝ)^(P.κ⁻¹))^d
  apply ((Real.summable_pow_mul_exp_neg_nat_mul k hc).mul_left (A*exp c)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : P.growth d n = A*((n:ℝ)^(P.κ⁻¹*d)) := by
    rw [growth,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),← mul_assoc,mul_pow,
      Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have h := Real.rpow_le_rpow_of_exponent_le hn' hk.le
  rw [Real.rpow_natCast] at h
  have hA : 0 ≤ A := by unfold A; positivity
  rw [he,Real.norm_eq_abs,abs_of_nonneg (by positivity),sub_eq_add_neg,← neg_mul,
    Real.exp_add]
  exact le_trans (le_of_eq (by ring : A * (n:ℝ)^(P.κ⁻¹*d) * (exp c * exp (-c * n)) =
    A*exp c * ((n:ℝ)^(P.κ⁻¹*d) * exp (-c*n))))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (exp_pos _).le) (by positivity))

def seriesBound (d : ℕ) (c : ℝ) := ∑' n : ℕ, P.growth d n * exp (c-c*n)

theorem packed_sum (hs : ∀ i, 0 ≤ s i) {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
    {I : Finset E} (hI : P.packed s b m I) {x : E} (hx : ‖x‖ ≤ m) :
    (∑ i ∈ I, exp (-c*P.work s b (x-i))) ≤ P.seriesBound (Module.finrank ℝ E) c := by
  classical
  let f := fun i => P.work s b (x-i)
  let a := fun i => ⌊f i⌋₊+1
  let J := I.image a
  have hA (i : E) (hi : i ∈ I) : a i ∈ J := Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to hA]
  apply le_trans _ ((P.shell_series (Module.finrank ℝ E) hc).sum_le_tsum J
    (fun n _ => by unfold growth; positivity))
  apply Finset.sum_le_sum
  intro n hn
  have h₀ : 1 ≤ (n:ℝ) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    simp [a]
  let K := I.filter (fun i => a i = n)
  have hsub : K ⊆ I := Finset.filter_subset _ _
  have h₁ : P.packed s b m K :=
    ⟨fun i hi => hI.1 _ (hsub hi),fun i hi j hj => hI.2 i (hsub hi) j (hsub hj)⟩
  have hh (i) (hi : i ∈ K) : f i ≤ n ∧ (n:ℝ) ≤ f i + 1 := by
    rw [← (Finset.mem_filter.mp hi).2]
    simp only [a,Nat.cast_add,Nat.cast_one]
    exact ⟨(Nat.lt_floor_add_one (f i)).le,
      add_le_add (Nat.floor_le (P.work_nonneg hs b _)) le_rfl⟩
  have hl := P.packing hs hm h₀ h₁ hx (fun i hi => (hh i hi).1)
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (exp_pos _).le)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  apply Real.exp_le_exp.mpr
  change -c * f i ≤ c - c * n
  linarith [mul_le_mul_of_nonneg_left (hh i hi).2 hc.le]

assert_kernel_only packed_sum
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
