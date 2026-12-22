import TetraStereo.Engine.RingRotorSplitRetroCompare

/-! # Uniform-noise comparison before unit range -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Response Response.Clock
variable {u k : ℝ} {ω : Ω} {f : ℝ → ℝ} {w : ℕ → Ω} {ℓ : ℕ → ℝ}
variable {S : ℕ → ℕ → ℝ} {T p q d : ℝ}

theorem read_ceiling {s : ℕ → ℝ} (ha : 0 ≤ a) (n : ℕ) (hp : 0 < p) :
    read a s (some n) p ≤ W a (rows s n) := by
  have hg : Good (rows s n) := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact ⟨exp_pos _,zero_le_one⟩
  have he := (envelope ha (hg.scale_good hp) (v := []) (by simp)).2
  simpa only [List.append_nil,Bridge.precision,mul_zero,shunt,zero_div,add_zero,
    (scale_sums a p _).1] using he

theorem prefix_charge_mono {s : ℕ → ℝ} (hs : s 0 = 0) {n m : ℕ} (h : n ≤ m) (a : ℝ) :
    Q (rows s n) * W a (rows s n) ≤ Q (rows s m) * W a (rows s m) := by
  simp only [(sums hs a _).1,(sums hs a _).2]
  exact mul_le_mul
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => (exp_pos _).le)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => (exp_pos _).le)

theorem short_charge (h : Tracks f S ℓ v) (hf : Extrema.Path f) (ha : 0 ≤ a)
    (hu : u < Extrema.hit f 1) :
    Tendsto (fun i => Q (rows (S i) (countAt (ℓ i) v u)) *
      W a (rows (S i) (countAt (ℓ i) v u)) / exp (2*ℓ i)) atTop (𝓝 0) := by
  obtain ⟨p,⟨hu',hp⟩,hp'⟩ := ((((hf.hit_left zero_lt_one).eventually
    (lt_mem_nhds hu)).and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one))).and
    (self_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1))).exists
  have hp' : p < 1 := hp'
  have hh := (((h.reciprocal hf p).mul (h.direct hf ha p)).div (h.base 1)).vanish
    h.large (by linarith only [hf.range_eq hp.le,hp'])
  simp only [base,one_mul] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro i
    dsimp only
    rw [(sums (h.start i) a _).2]
    exact div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => (exp_pos _).le)
      (W_nonneg _ _)) (exp_pos _).le
  · intro i
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    apply prefix_charge_mono (h.start i)
    exact Nat.le_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right hu'.le (h.speed i).le))

theorem before_read (h : Tracks f S ℓ v) (hf : Extrema.Path f) (ha : 0 ≤ a)
    (hu : 0 < u) (ht : u < Extrema.hit f 1) (hp : 0 < p) :
    Tendsto (fun i => read a (S i) (some (countAt (ℓ i) v u)) (p*exp (2*ℓ i)) /
      W a (rows (S i) (countAt (ℓ i) v u))) atTop (𝓝 1) := by
  let N i := countAt (ℓ i) v u
  have hn : ∀ᶠ i in atTop, 1 ≤ N i :=
    (index_large h le_rfl hu).mono fun _ hi => (show 1 ≤ lengthAt _ _ _ from Nat.succ_pos _).trans hi
  have hs := (short_charge h hf ha ht).div_const p
  simp only [zero_div] at hs
  have hl := (tendsto_const_nhds (x := (1:ℝ))).div (hs.const_add 1) (by norm_num)
  rw [add_zero,div_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hn] with i hi
    have hr := mul_pos hp (exp_pos (2*ℓ i))
    have hw : 0 < W a (rows (S i) (N i)) :=
      (positive (N := some (N i)) ha (h.start i) hi hr).trans_le (read_ceiling ha _ hr)
    rw [le_div_iff₀ hw,Pi.div_apply,one_div,inv_mul_eq_div,div_div, mul_comm (exp _) p]
    have hx := (bounds (S := S i) (k := N i) (N := some (N i)) ha hr le_rfl).1
    exact hx

  · filter_upwards [hn] with i hi
    have hr := mul_pos hp (exp_pos (2*ℓ i))
    have hw : 0 < W a (rows (S i) (N i)) :=
      (positive (N := some (N i)) ha (h.start i) hi hr).trans_le (read_ceiling ha _ hr)
    exact (div_le_one hw).mpr (read_ceiling ha _ hr)

assert_kernel_only before_read

end TetraStereo.Engine.RingSaddle.Depth
