import TetraStereo.Engine.RingRotorSplitArcCoins
import TetraStereo.Engine.RingRotorSplitSwitchBrownian
import Mathlib.Probability.Independence.InfinitePi

/-!
# The exact two-colour law for the limiting velocity crossings

Here the sources are a Brownian clock and an independent normal sequence.
A retained point compares adjacent normals, so the pair variables themselves
are not independent. The entire set of retained indices is uniform.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc
open MeasureTheory ProbabilityTheory Set Filter Launch Launch.FiniteShift Wiener Real

abbrev noiseLaw := Measure.infinitePi fun _ : ℕ => normal

def sample (n : ℕ) (w : ℕ → ℝ) (i : Fin (n+1)) := w i.val

@[fun_prop] lemma measurable_sample (n : ℕ) : Measurable (sample n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

theorem sample_law (n : ℕ) :
    noiseLaw.map (sample n) = standard (Fin (n+1)) := by
  have hin : iIndepFun (fun i (w : ℕ → ℝ) => w i) noiseLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => normal) (X := fun _ => id) (fun _ => measurable_id)
  have hi : iIndepFun (fun i : Fin (n+1) => fun w : ℕ → ℝ => w i.val) noiseLaw :=
    hin.precomp Fin.val_injective
  have hm := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin (n+1) => (measurable_pi_apply i.val).aemeasurable)).mp hi
  simpa only [noiseLaw, Measure.infinitePi_map_eval] using hm

def number (n : ℕ) (w : ℕ → ℝ) := (flips (sample n w)).card

lemma count_meas (n k : ℕ) : MeasurableSet {w | (flips (n := n) w).card = k} := by
  have he : {w : Fin (n+1) → ℝ | (flips w).card = k} =
      ⋃ r : {s : Finset (Fin n) // s.card = k}, {w | flips w = r.val} := by
    ext w
    simp only [mem_setOf, mem_iUnion]
    exact ⟨fun h => ⟨⟨flips w,h⟩,rfl⟩, fun ⟨r,h⟩ => h.symm ▸ r.property⟩
  rw [he]
  exact MeasurableSet.iUnion fun r => flips_meas _

theorem count_prob (n k : ℕ) : noiseLaw.real {w | number n w = k} =
    n.choose k * (1/2)^n := by
  rw [← retained_count, ← sample_law, map_measureReal_apply (measurable_sample n) (count_meas n k)]
  rfl

theorem effective (n : ℕ) :
    ∀ᵐ w ∂noiseLaw, number n w =
      (Finset.univ.filter fun i : Fin n => w i.val * w (i.val+1) < 0).card := by
  have he := flips_correct n
  rw [← sample_law] at he
  filter_upwards [ae_of_ae_map (measurable_sample n).aemeasurable he] with w hw
  apply congrArg Finset.card
  ext i
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact hw i

lemma split_mass (t : ℝ) (m k : ℕ) :
    Switch.mass t (m+k) * ((m+k).choose k * (1/2)^(m+k) : ℝ) =
      Switch.mass (t/2) k * Switch.mass (t/2) m := by
  have he : ((m+k).choose k : ℝ) * m.factorial * k.factorial = (m+k).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m k
  have hc : ((m+k).choose k : ℝ) =
      (m+k).factorial / ((m.factorial:ℝ) * k.factorial) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact he
  have hf : exp (-t) = exp (-(t/2)) * exp (-(t/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold Switch.mass
  rw [hf,hc,pow_add,pow_add,div_pow,div_pow,div_pow,div_pow]
  field_simp
  ring

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ mΩ} {B : ℝ → Ω → ℝ} {c d : ℝ}

/-- Conditionally on the original stopped history, the counts of kept
and discarded switches have the product of two half-rate Poisson laws. -/
theorem split (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d)
    (E : Set Ω) (hE : MeasurableSet[P.history c] E) (k m : ℕ) :
    (μ.prod noiseLaw).real
      {q | q.1 ∈ E ∧ turnsSeen B c d q.1 = m+k ∧ number (turnsSeen B c d q.1) q.2 = k} =
      μ.real E * (Switch.mass (log (d/c)/2) k * Switch.mass (log (d/c)/2) m) := by
  have he : {q : Ω × (ℕ → ℝ) | q.1 ∈ E ∧ turnsSeen B c d q.1 = m+k ∧
      number (turnsSeen B c d q.1) q.2 = k} =
      (E ∩ {ω | turnsSeen B c d ω = m+k}) ×ˢ {w | number (m+k) w = k} := by
    ext q
    simp only [mem_setOf_eq, mem_prod, mem_inter_iff]
    constructor
    · rintro ⟨ha,hb,hz⟩
      exact ⟨⟨ha,hb⟩, by rwa [← hb]⟩
    · rintro ⟨⟨ha,hb⟩,hz⟩
      exact ⟨ha,hb,by rwa [hb]⟩
  rw [he,measureReal_prod_prod,P.poisson hc hd _ hE,count_prob,mul_assoc,← split_mass]
  rfl

assert_kernel_only effective
assert_kernel_only split
end TetraStereo.Engine.RingSaddle.Spectral.Arc
