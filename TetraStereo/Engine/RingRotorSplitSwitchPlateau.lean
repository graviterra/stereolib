import TetraStereo.Engine.RingRotorSplitSwitchOrderSlope

/-!
# Prefix separation controls the slope even with an infinite continuation

A record can have a different horizon in every row of the triangular array.
We pass a single pair of deterministic bounds to arbitrary finite limits
before normalizing, then recover derivatives from pointwise information.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Response
open Bridge.Scale

variable {a t : ℝ} {z : ℕ → ℝ × ℝ} {u : Word}

theorem total_bounds (ha : 0 ≤ a) (ht : 0 < t)
    (hz : ∀ i, 0 < (z i).1 ∧ 0 ≤ (z i).2)
    (hb : BddAbove (Set.range fun n => prefixValue a z n 1))
    (hu : ∀ᶠ n in atTop, u <+: (List.range n).map z) :
    W a u / (1 + Q u * W a u / t) ≤ total a z t ∧
    (0 < Q u → total a z t ≤ W a u + t / Q u) := by
  have hl := prefix_limit_of_bound a (fun i => (hz i).2) hb ht
  have hg (n : ℕ) : Good ((List.range n).map z) := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact hz i
  constructor
  · exact ge_of_tendsto hl (hu.mono fun n hn => (at_prefix ha ht (hg n) hn).1)
  · exact fun hq => le_of_tendsto hl (hu.mono fun n hn => (at_prefix ha ht (hg n) hn).2 hq)

variable {v w : ℕ → Word} {J : ℕ → ℝ → ℝ}

theorem flat (hv : Encloses a J v) (hw : Encloses a J w)
    (hs : ∀ᶠ n in atTop, Shape (J n))
    (hp : ∀ᶠ n in atTop, 0 < W a (v n) ∧ 0 < Q (w n))
    (h₀ : Tendsto (fun n => Q (v n) * W a (v n)) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => W a (w n) / W a (v n)) atTop (𝓝 1))
    (h₂ : Tendsto (fun n => 1 / (Q (w n) * W a (v n))) atTop (𝓝 0))
    (ht : 0 < t) :
    Tendsto (fun n => response (J n) t) atTop (𝓝 0) ∧
    Tendsto (fun n => J n t / J n 1) atTop (𝓝 1) := by
  have h (x : ℝ) (hx : 0 < x) := low hv hw hp h₀ h₁ h₂ hx
  have he := Order.log_slope (A := fun _ => 1) (J := J) (s := fun n => W a (v n)) ht
    (hp.and hs |>.mono fun _ hn => ⟨hn.1.1,hn.2⟩) h zero_lt_one (hasDerivAt_const _ _)
  have hg := (h t ht).div (h 1 zero_lt_one) one_ne_zero
  rw [div_one] at hg
  exact ⟨by simpa using he,hg.congr' (hp.mono fun n hn =>
    div_div_div_cancel_right₀ hn.1.ne' _ _)⟩

theorem steep (hv : Encloses a J v) (hw : Encloses a J w)
    (hs : ∀ᶠ n in atTop, Shape (J n))
    (hp : ∀ᶠ n in atTop, 0 < Q (v n) ∧ 0 < Q (w n) ∧ 0 < W a (w n))
    (h₀ : Tendsto (fun n => Q (v n) * W a (v n)) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => Q (v n) / Q (w n)) atTop (𝓝 1))
    (h₂ : Tendsto (fun n => 1 / (Q (w n) * W a (w n))) atTop (𝓝 0))
    (ht : 0 < t) :
    Tendsto (fun n => response (J n) t) atTop (𝓝 1) ∧
    Tendsto (fun n => J n t / J n 1) atTop (𝓝 t) := by
  have h (x : ℝ) (hx : 0 < x) := high hv hw hp h₀ h₁ h₂ hx
  have hh (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => J n x / (Q (v n))⁻¹) atTop (𝓝 x) := by
    simpa only [div_inv_eq_mul,mul_comm] using h x hx
  have he := Order.log_slope (A := fun x => x) (J := J) (s := fun n => (Q (v n))⁻¹) ht
    (hp.and hs |>.mono fun _ hn => ⟨inv_pos.mpr hn.1.1,hn.2⟩) hh ht (hasDerivAt_id' _)
  exact ⟨by simpa [ht.ne'] using he,
    gain (hp.mono fun _ hn => hn.1.ne') (h 1 zero_lt_one) (h t ht)⟩

assert_kernel_only total_bounds
assert_kernel_only flat
assert_kernel_only steep
end TetraStereo.Engine.RingSaddle.Response
