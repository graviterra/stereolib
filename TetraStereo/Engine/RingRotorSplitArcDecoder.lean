import TetraStereo.Engine.RingRotorSplitArcQuotient

/-!
# The minimality argument for positive drift, as a measurable reconstruction

With any positive base b, two sequences of densities at drift values tending to
zero suffice. On the null sets of individual densities their versions may vary.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock Spectrum

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} [IsProbabilityMeasure μ] {b x : ℝ}

def Process.densityAt (P : Process μ ℱ B) (b x : ℝ) (ω : BrownianPath) :=
  ((P.curveLaw x).rnDeriv (P.curveLaw b) (rangeCurve ω)).toReal

lemma Process.density_value (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law b, P.densityAt b x ω = ratioValue ω b x := by
  filter_upwards [P.curve_likelihood hb hx,P.full_square hb] with ω h hs
  rw [(switch_quotient hs hb hx).tprod_eq] at h
  exact h

def pack (L : ℕ → ℝ × ℝ) (n : ℕ) := ((2 * (L n).1 / (L n).2 : ℝ) : ℂ)

def Process.densityList (P : Process μ ℱ B) (b : ℝ) (ω : BrownianPath) (n : ℕ) :=
  (P.densityAt b (probe n) ω, P.densityAt b (2*probe n) ω)

def decoded (ω : BrownianPath) (q : ℝ × (ℕ → ℝ)) :=
  q.1 = shortfall ω ∧ Good q.2 ∧ range q.2 = switches ω

theorem Process.reconstruct_turns (P : Process μ ℱ B) :
    ∃ D : (ℕ → ℝ × ℝ) → ℝ × (ℕ → ℝ), Measurable D ∧
      ∀ b > 0, ∀ᵐ ω ∂P.law b, decoded ω (D (P.densityList b ω)) := by
  obtain ⟨D,hm,hd⟩ := decode
  have hp : Measurable pack := by unfold pack; fun_prop
  refine ⟨D ∘ pack,hm.comp hp,fun b hb => ?_⟩
  have h₁ := ae_all_iff.mpr fun n => P.density_value hb (probe_pos n)
  have h₂ := ae_all_iff.mpr fun n => P.density_value hb
    (mul_pos zero_lt_two (probe_pos n))
  filter_upwards [P.full_list hb,P.full_square hb,h₁,h₂] with ω hl hs h₁ h₂
  obtain ⟨m,_,hv,ht,he⟩ := hl.exists
  let r := ranges atTime (horizon m) ω
  have hg : Good r := ⟨hv.positive,hv.ordered,ht⟩
  let q : eligible := ⟨(shortfall ω,r),hg⟩
  have hq : pack (P.densityList b ω) = queries q := by
    funext n
    simp only [pack,Process.densityList,h₁ n,h₂ n]
    exact ratio_double hs hg he hb (probe_pos n)
  rw [Function.comp_apply,hq,hd]
  exact ⟨rfl,hg,he⟩

/-- Every statistic admitting measurable versions of the countable
density list recovers the entire marked parameter pair. -/
theorem Process.minimal (P : Process μ ℱ B) (hb : 0 < b)
    {Y : Type*} [MeasurableSpace Y] (T : (Ioi (0:ℝ) → ℝ) → Y)
    (h : ∀ n, ∃ f : Y → ℝ × ℝ, Measurable f ∧
      ∀ᵐ ω ∂P.law b, f (T (rangeCurve ω)) = P.densityList b ω n) :
    ∃ g : Y → ℝ × (ℕ → ℝ), Measurable g ∧
      ∀ᵐ ω ∂P.law b, decoded ω (g (T (rangeCurve ω))) := by
  choose f hm hf using h
  obtain ⟨D,hD,hg⟩ := P.reconstruct_turns
  refine ⟨D ∘ (fun y n => f n y),hD.comp (measurable_pi_lambda _ hm),?_⟩
  filter_upwards [hg b hb,ae_all_iff.mpr hf] with ω hd he
  rw [Function.comp_apply,funext he]
  exact hd

assert_kernel_only Process.reconstruct_turns
assert_kernel_only Process.minimal
end TetraStereo.Engine.RingSaddle.Wiener
