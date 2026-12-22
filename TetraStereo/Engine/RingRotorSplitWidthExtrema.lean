import TetraStereo.Engine.RingRotorSplitWidthPanel
import TetraStereo.Engine.RingRotorSplitResponseMapping

/-! # A joint invariance principle for two weighted log sums -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

abbrev Interval := Icc (0:ℝ) 1

def peak (f : C(Interval,ℝ)) : ℝ := sSup (Set.range f)

theorem peak_bound (f g : C(Interval,ℝ)) : peak f ≤ peak g + dist f g := by
  haveI : Nonempty Interval := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t,rfl⟩
  have h₁ : g t ≤ peak g :=
    le_csSup (isCompact_range g.continuous).bddAbove ⟨t,rfl⟩
  have h₂ := ContinuousMap.dist_apply_le_dist (f := f) (g := g) t
  rw [Real.dist_eq] at h₂
  linarith [(abs_le.mp h₂).2]

theorem peak_cont : Continuous peak := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  have h := peak_bound g f
  rw [dist_comm] at h
  constructor <;> linarith [peak_bound f g]

def level (v : ℝ) (n : ℕ) := √(((n:ℝ)+1)*v)
def budget (a b : ℝ) (n : ℕ) := a + b*log ((n:ℝ)+1)

theorem comparison {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {a b d v y : ℝ} (hd : 0 < d) (hv : 0 < v)
    {F : (j : ℕ) → Fin (u j+1) → ℝ} {Y : ℕ → ℝ} (hy : Tendsto Y atTop (𝓝 y))
    (h : ∀ j, Panel (u j) (F j) (d*level v (u j)) (budget a b (u j)) (Y j)) :
    Tendsto (fun j => scaled (u j) (F j) (d*level v (u j))) atTop (𝓝 y) := by
  have hh := (error_limit (a := a) (b := b+1) (v := v)).comp hu
  have hh' := hh.div_const d
  rw [zero_div] at hh'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto _ atTop (𝓝 y) from by simpa using hy.sub hh')
    (show Tendsto _ atTop (𝓝 y) from by simpa using hy.add hh')
  all_goals
    intro j
    have hb := (h j).finite_bound (mul_pos hd (by unfold level; positivity))
    have he : (budget a b (u j) + log ((u j:ℝ)+1)) / (d*level v (u j)) =
        (a+(b+1)*log ((u j:ℝ)+1))/level v (u j)/d := by unfold budget; ring
    rw [he,abs_le] at hb
    unfold level at *
    linarith

assert_kernel_only peak_cont
assert_kernel_only comparison
end TetraStereo.Engine.RingSaddle.Width
