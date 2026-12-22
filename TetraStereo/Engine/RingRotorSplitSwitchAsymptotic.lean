import TetraStereo.Engine.RingRotorSplitSwitchGain

/-!
# Two gain limits from prefix separation

The low-gain case needs a stable direct sum across two prefixes. The
high-gain case needs a stable reciprocal sum. In each case the product
of the two sums passes through order one between those prefixes.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Response
variable {a t : ℝ} {u v w : ℕ → Word} {J : ℕ → ℝ → ℝ}

def Encloses (a : ℝ) (J : ℕ → ℝ → ℝ) (u : ℕ → Word) : Prop :=
  ∀ t > 0, ∀ᶠ n in atTop,
    W a (u n) / (1 + Q (u n) * W a (u n) / t) ≤ J n t ∧
    (0 < Q (u n) → J n t ≤ W a (u n) + t / Q (u n))

theorem encloses_word (ha : 0 ≤ a) (hw : ∀ᶠ n in atTop, Good (w n))
    (hu : ∀ᶠ n in atTop, u n <+: w n) :
    Encloses a (fun n => reading a (w n)) u := by
  intro t ht
  filter_upwards [hw,hu] with n hv hn
  exact at_prefix ha ht hv hn

theorem low (hu : Encloses a J u) (hv : Encloses a J v)
    (hp : ∀ᶠ n in atTop, 0 < W a (u n) ∧ 0 < Q (v n))
    (h₀ : Tendsto (fun n => Q (u n) * W a (u n)) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => W a (v n) / W a (u n)) atTop (𝓝 1))
    (h₂ : Tendsto (fun n => 1 / (Q (v n) * W a (u n))) atTop (𝓝 0))
    (ht : 0 < t) :
    Tendsto (fun n => J n t / W a (u n)) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x := (1:ℝ))).div
    ((h₀.div_const t).const_add (1:ℝ)) (by simp)
  have hh := h₁.add (h₂.const_mul t)
  rw [zero_div,add_zero,div_one] at hl
  rw [mul_zero,add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [hu t ht,hp] with n hn h
    dsimp only [Pi.div_apply]
    rw [le_div_iff₀ h.1,div_mul_eq_mul_div,one_mul]
    exact hn.1
  · filter_upwards [hv t ht,hp] with n hn h
    refine (div_le_div_of_nonneg_right (hn.2 h.2) h.1.le).trans ?_
    rw [add_div,div_div,← mul_div_assoc,mul_one]


theorem high (hu : Encloses a J u) (hv : Encloses a J v)
    (hp : ∀ᶠ n in atTop, 0 < Q (u n) ∧ 0 < Q (v n) ∧ 0 < W a (v n))
    (h₀ : Tendsto (fun n => Q (u n) * W a (u n)) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => Q (u n) / Q (v n)) atTop (𝓝 1))
    (h₂ : Tendsto (fun n => 1 / (Q (v n) * W a (v n))) atTop (𝓝 0))
    (ht : 0 < t) :
    Tendsto (fun n => Q (u n) * J n t) atTop (𝓝 t) := by
  have hl := (h₁.mul_const t).div ((h₂.const_mul t).const_add 1) (by simp)
  have hh := h₀.add_const t
  rw [mul_zero,add_zero,div_one,one_mul] at hl
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [hv t ht,hp] with n hn h
    obtain ⟨hx,hy,hz⟩ := h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn.1 hx.le)
    apply le_of_eq
    dsimp only [Pi.div_apply]
    field_simp
    ring
  · filter_upwards [hu t ht,hp] with n hn h
    refine (mul_le_mul_of_nonneg_left (hn.2 h.1) h.1.le).trans ?_
    rw [mul_add,mul_div_cancel₀ _ h.1.ne']

theorem gain {z : ℕ → ℝ} {b : ℝ}
    (h : ∀ᶠ n in atTop, z n ≠ 0)
    (h₀ : Tendsto (fun n => z n * J n 1) atTop (𝓝 1))
    (h₁ : Tendsto (fun n => z n * J n t) atTop (𝓝 b)) :
    Tendsto (fun n => J n t / J n 1) atTop (𝓝 b) := by
  have he := h₁.div h₀ one_ne_zero
  rw [div_one] at he
  exact he.congr' (h.mono fun _ hx => mul_div_mul_left _ _ hx)

assert_kernel_only low
assert_kernel_only high
assert_kernel_only gain
end TetraStereo.Engine.RingSaddle.Response
