import TetraStereo.Engine.RingRotorSplitWidthRadius

/-! # Uniform physical panel bounds from polynomial ordering of the mesh -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open Split Split.Storage

variable {ι : Type*} [Fintype ι] [Unique ι]

def storage (D : Device ι) {S : Schedule ι} (H : CompactSteps S)
    (n : ℕ) (i : Fin (n+1)) := D.oscillation H i

/-- A single pair of constants works for every horizon and all clocks with
these common coefficient bounds. The two extrema come from one clock. -/
theorem physical (D : Device ι) {α K s c C v : ℝ} {L : ℝ≥0}
    (ha : 0 ≤ α) (hv : 0 < v) (hc : 0 < c) (hL : 0 < (L:ℝ))
    (hs : 0 ≤ s) (hδ : Power.Size (fun n => D.mesh (n-1)) s) :
    ∃ M : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (S : Schedule ι) (H : CompactSteps S),
      c ≤ H.lo → H.hi ≤ C → (∀ j, AntilipschitzWith L (frame S j)) →
    ∀ x : ℕ → ℝ, (∀ j, S.a j / S.b j = exp (x j)) → (∀ j, |x j| ≤ K) →
    ∀ n : ℕ, M ≤ n+1 → ∀ f, Nodes x n v f →
      Panel n (information α n x) (2*level v n) (budget A s n) (peak f) ∧
      Panel n (storage D H n) (level v n) (budget A s n) (peak (-f)) := by

  obtain ⟨w,hw⟩ := D.polynomial_bound hδ hs
  let W := max 1 w
  have hW : 0 < W := zero_lt_one.trans_le (le_max_left _ _)
  have hb (j) : D.radius j ≤ W := (hw j).trans (le_max_right _ _)
  obtain ⟨a,_,h₁,_,h₂⟩ := hδ
  obtain ⟨m,hm⟩ := eventually_atTop.mp h₂
  let M := m+1
  let b := slack K c C - log (a/L)
  let d := log (C*(2*W)) + slack K c C
  let A := max (max 0 (allowance K α)) (max d (loss K M + b))
  have hu : max 0 (allowance K α) ≤ A := le_max_left _ _
  have hl : max d (loss K M + b) ≤ A := le_max_right _ _
  refine ⟨M,A,(le_max_left _ _).trans hu,?_⟩
  intro S H h₀ hH hi x hx hk n hn f hf
  have he : A ≤ budget A s n :=
    le_add_of_nonneg_right (mul_nonneg hs (log_nonneg (by simp)))
  refine ⟨information_panel hf hv hk ha ((le_max_right _ _).trans (hu.trans he)),?_⟩
  refine opposite_panel (s := s) (a := d) (b := b) hf hv hk
    (Nat.succ_pos m) hn hs (fun i => radius_upper D H hx hk hc h₀ hH hW hb i)
    ?_ ((le_max_left _ _).trans (hl.trans he))
    (add_le_add ((le_max_right _ _).trans hl) le_rfl)
  intro i hi'
  apply radius_lower D H hx hk hc h₀ hH hL hi h₁
  simpa using (hm (i.val+1) ((Nat.le_succ m).trans hi')).1

assert_kernel_only physical

end TetraStereo.Engine.RingSaddle.Width
