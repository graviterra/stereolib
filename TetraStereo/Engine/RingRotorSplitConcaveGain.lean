import TetraStereo.Engine.RingRotorSplitConcaveLimit

/-!
# Marginal response from fixed-factor gains
One fixed factor suffices for either extreme. Even at an intermediate response,
only forward factors approaching one are required to pass slopes to the limit.
The schedules, horizons and working scales may all vary.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Bridge.Scale

variable {g : ℝ → ℝ} {x k : ℝ}

theorem Shape.gain (h : Shape g) (hx : 0 < x) (hg : 0 < g x) (hk : 1 < k) :
    (g (k*x) / g x - 1) / (k-1) ≤ response g x ∧
    response g x ≤ k * ((g (k*x) / g x - 1) / (k-1)) := by
  have hk' := zero_lt_one.trans hk
  constructor
  · rw [div_le_iff₀ (sub_pos.mpr hk)]
    linarith only [(h.sharp hx hg hk').2]
  · obtain ⟨p,hp⟩ := h x hx
    have hu := mul_pos hk' hx
    have he := (hp.secants hx hu).1
    rw [hp.response_eq hx]
    field_simp at he ⊢
    exact (le_div_iff₀ (sub_pos.mpr hk)).mpr he

variable {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ} {t : ι → ℝ}

theorem slope_zero (hk : 1 < k)
    (h : ∀ᶠ i in l, Shape (f i) ∧ 0 < t i ∧ 0 < f i (t i))
    (hg : Tendsto (fun i => f i (k*t i) / f i (t i)) l (𝓝 1)) :
    Tendsto (fun i => response (f i) (t i)) l (𝓝 0) := by
  have ht := (((hg.sub_const 1).div_const (k-1)).const_mul k)
  rw [sub_self,zero_div,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [h] with i hi
    exact (hi.1.bounds hi.2.1).1
  · filter_upwards [h] with i hi
    exact (hi.1.gain hi.2.1 hi.2.2 hk).2

theorem slope_one (hk : 1 < k)
    (h : ∀ᶠ i in l, Shape (f i) ∧ 0 < t i ∧ 0 < f i (t i))
    (hg : Tendsto (fun i => f i (k*t i) / f i (t i)) l (𝓝 k)) :
    Tendsto (fun i => response (f i) (t i)) l (𝓝 1) := by
  have ht := (hg.sub_const 1).div_const (k-1)
  rw [div_self (sub_pos.mpr hk).ne'] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with i hi
    exact (hi.1.gain hi.2.1 hi.2.2 hk).1
  · filter_upwards [h] with i hi
    exact (hi.1.bounds hi.2.1).2

/-- It is enough to sample a sequence of forward factors approaching one and
to know that the limiting secants at those factors converge. -/
theorem slope_limit {q A : ℕ → ℝ} {D : ℝ}
    (hq : ∀ n, 1 < q n) (hq' : Tendsto q atTop (𝓝 1))
    (h : ∀ᶠ i in l, Shape (f i) ∧ 0 < t i ∧ 0 < f i (t i))
    (hg : ∀ n, Tendsto (fun i => f i (q n * t i) / f i (t i)) l (𝓝 (A n)))
    (hd : Tendsto (fun n => (A n - 1)/(q n - 1)) atTop (𝓝 D)) :
    Tendsto (fun i => response (f i) (t i)) l (𝓝 D) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨n,hn⟩ := (hd.eventually (lt_mem_nhds hb)).exists
    have ht := ((hg n).sub_const 1).div_const (q n - 1)
    filter_upwards [h,ht.eventually (lt_mem_nhds hn)] with i hi hi'
    exact lt_of_lt_of_le hi' (hi.1.gain hi.2.1 hi.2.2 (hq n)).1
  · intro b hb
    have hupper := hq'.mul hd
    rw [one_mul] at hupper
    obtain ⟨n,hn⟩ := (hupper.eventually (gt_mem_nhds hb)).exists
    have ht := (((hg n).sub_const 1).div_const (q n - 1)).const_mul (q n)
    filter_upwards [h,ht.eventually (gt_mem_nhds hn)] with i hi hi'
    exact lt_of_le_of_lt (hi.1.gain hi.2.1 hi.2.2 (hq n)).2 hi'

/-- Convergence of all forward gains to a differentiable profile. -/
theorem slope_profile {A : ℝ → ℝ} {D : ℝ}
    (h : ∀ᶠ i in l, Shape (f i) ∧ 0 < t i ∧ 0 < f i (t i))
    (hg : ∀ k > 1, Tendsto (fun i => f i (k * t i) / f i (t i)) l (𝓝 (A k)))
    (ha : A 1 = 1) (hd : HasDerivAt A D 1) :
    Tendsto (fun i => response (f i) (t i)) l (𝓝 D) := by
  let q := fun n : ℕ => (1:ℝ) + 1/((n:ℝ)+1)
  have hq : ∀ n, 1 < q n := by
    intro n
    exact lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto q atTop (𝓝 1) := by
    simpa [q] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  refine slope_limit (A := A ∘ q) hq ht h (fun n => hg _ (hq n)) ?_
  have hne : Tendsto q atTop (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => (hq n).ne'⟩
  simpa only [Function.comp_def,slope_def_field,ha] using hd.tendsto_slope.comp hne

assert_kernel_only slope_zero
assert_kernel_only slope_one
assert_kernel_only slope_limit
assert_kernel_only slope_profile
end TetraStereo.Engine.RingSaddle.Bridge.Scale
end
