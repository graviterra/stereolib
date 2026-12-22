import TetraStereo.Engine.RingRotorSplitGapsGrid

/-! # Pathwise block extrema on arbitrary positive-length intervals -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

open Response.Clock
variable {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
  {α v U T a p ε : ℝ}

structure Records (f : ℝ → ℝ) (U T a p : ℝ) : Prop where
  box : ∀ t ∈ Icc U T, f t ≤ a ∧ -f t ≤ p
  top : ∃ t ∈ Icc U T, f t = a
  bot : ∃ t ∈ Icc U T, -f t = p

theorem Records.sample (hr : Records f U T a p) (h : Tracks f S L v)
    (hf : Continuous f) (hu : 0 ≤ U) (ht : U < T) (he : 0 < ε) :
    ∀ᶠ n in atTop, Sample (S n) (cut L v U n) (cut L v T n) (L n) a p ε := by
  have hT := hu.trans ht.le
  filter_upwards [grid_near h hf hT he,cut_order h hu ht] with n hn ho
  let r := rate (L n) v
  have hp : 0 < r := h.speed n
  have hl := h.scale n
  have cap (i : ℕ) (hi : i ≤ cut L v T n) : (i:ℝ) ≤ T*r :=
    (Nat.cast_le.mpr hi).trans (Nat.floor_le (mul_nonneg hT hp.le))
  have wit (t : ℝ) (ht' : t ∈ Icc U T) :
      ∃ i ∈ Finset.Ico (cut L v U n) (cut L v T n), |S n (i+1)/L n-f t| ≤ ε := by
    let j := cut L v t n
    have h₁ : cut L v U n ≤ j := Nat.floor_mono (mul_le_mul_of_nonneg_right ht'.1 hp.le)
    have h₂ : j ≤ cut L v T n := Nat.floor_mono (mul_le_mul_of_nonneg_right ht'.2 hp.le)
    let i := min j (cut L v T n-1)
    have hi : i < cut L v T n := by unfold i; omega
    refine ⟨i,Finset.mem_Ico.mpr ⟨by unfold i; omega,hi⟩,hn t ⟨hu.trans ht'.1,ht'.2⟩ _
      (cap (i+1) hi) ?_ ?_⟩
    · have hb : (j:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast (show j ≤ i+1 by unfold i; omega)
      exact (Nat.lt_floor_add_one (t*r)).le.trans (add_le_add_left hb _)
    · push_cast
      exact add_le_add_left ((Nat.cast_le.mpr (min_le_left _ _)).trans
        (Nat.floor_le (mul_nonneg (hu.trans ht'.1) hp.le))) _
  constructor
  · intro i hi hj
    let t := max U ((i:ℝ)/r)
    have htt : t ∈ Icc U T := ⟨le_max_left _ _,max_le ht.le ((div_le_iff₀ hp).mpr (cap i hj))⟩
    have hx := hn t ⟨hu.trans htt.1,htt.2⟩ i (cap i hj) (by
      change max U ((i:ℝ)/r) * r ≤ _
      rw [max_mul_of_nonneg _ _ hp.le,div_mul_cancel₀ _ hp.ne']
      exact max_le ((Nat.lt_floor_add_one (U*r)).le.trans
        (add_le_add_left (Nat.cast_le.mpr hi) _)) (by linarith))
      (by
        exact ((div_le_iff₀ hp).mp (le_max_right U ((i:ℝ)/r))).trans (by linarith))
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    obtain ⟨h₃,h₄⟩ := hr.box t htt
    rw [← div_le_iff₀ hl,← div_le_iff₀ hl,neg_div]
    constructor <;> linarith
  · obtain ⟨t,ht',ha⟩ := hr.top
    obtain ⟨i,hi,hx⟩ := wit t ht'
    refine ⟨i,hi,(le_div_iff₀ hl).mp ?_⟩
    linarith [(abs_le.mp hx).1]
  · obtain ⟨t,ht',ha⟩ := hr.bot
    obtain ⟨i,hi,hx⟩ := wit t ht'
    refine ⟨i,hi,(le_div_iff₀ hl).mp ?_⟩
    rw [neg_div]
    linarith [(abs_le.mp hx).2]

theorem Records.rates (hr : Records f U T a p) (h : Tracks f S L v)
    (hf : Continuous f) (hu : 0 ≤ U) (ht : U < T) (ha : 0 ≤ α) :
    Rates L α S (cut L v U) (cut L v T) a p := by
  have ht' := hu.trans_lt ht
  have hv := h.pos
  refine sample_rates ha h.large (div_pos ht' hv) (Eventually.of_forall fun n => ?_)
    (fun _ => hr.sample h hf hu ht)
  unfold cut
  refine (Nat.floor_le (mul_nonneg ht'.le (h.speed n).le)).trans (le_of_eq ?_)
  unfold rate
  ring

assert_kernel_only Records.rates

end TetraStereo.Engine.RingSaddle.Profile.Block
