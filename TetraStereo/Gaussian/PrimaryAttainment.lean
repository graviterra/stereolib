import TetraStereo.Gaussian.PrimarySelector
import TetraStereo.Gaussian.PrimaryDisintegrate

/-!
# Graviterra — measurable attainment and integrated optimal agreement

A measured law has a measurable family of optimal companion comparisons.
All comparison law families are allowed. The same selection argument gives
the integrable sum of the largest h prices, a finite split into adjacent
kernel lengths at each point and exact agreement in the plentiful-arity
regime.
-/

noncomputable section
namespace Graviterra.Primary
open MeasureTheory Filter Topology Finset
variable {X ι : Type*} [MeasurableSpace X] [Countable ι]

theorem measurable_series {g : ι → X → ℝ} (m : ∀ i, Measurable (g i))
    (s : ∀ x, Summable (fun i => g i x)) :
    Measurable (fun x => ∑' i, g i x) :=
  measurable_of_tendsto_metrizable' atTop
    (fun t : Finset ι => Finset.measurable_fun_sum t (fun i _ => m i))
    (tendsto_pi_nhds.mpr fun x => (s x).hasSum)

namespace Family
variable (F : Family X ι) (d : ι → ℕ) (hd : ∀ i, 0 < d i)

def picked (f : X → ι) (hf : Fibres f) : Family X ι where
  atPoint x := Law.companion (f x) 0
  meas p k := hf.paste (g := fun i _ => ((Law.companion i 0).primary p).w k)
    (fun _ => measurable_const)

def compare (L : Family X ι) (x : X) :=
  (F.atPoint x).agreement d (L.atPoint x)

omit [Countable ι] in
theorem part_series (L : Family X ι) (x : X) (p : ι) :
    Summable (fun i => (F.atPoint x).weights.atom p i / ((i:ℝ)+1) *
      (((L.atPoint x).primary p).w (i+1) / d p)) := by
  apply Summable.of_nonneg_of_le _
    _ (((F.atPoint x).first_step p).summable.mul_right (1 / (d p:ℝ)))
  · exact fun i => mul_nonneg (div_nonneg ((F.atPoint x).weights.nonneg _ _) (by positivity))
      (div_nonneg (((L.atPoint x).primary p).nonneg _) (by positivity))
  exact fun i => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (((L.atPoint x).primary p).bound _) (by positivity))
    (div_nonneg ((F.atPoint x).weights.nonneg _ _) (by positivity))

include hd

theorem compare_meas (L : Family X ι) : Measurable (F.compare d L) := by
  have m (p : ι) : Measurable (fun x =>
      (F.atPoint x).agreementPart d (L.atPoint x) p) := by
    apply measurable_series (g := fun i x => F.atom (p,i) x / ((i:ℝ)+1) *
      (((L.atPoint x).primary p).w (i+1) / d p)) _ (fun x => F.part_series d L x p)
    exact fun i => ((F.measurable_atom _).div_const _).mul ((L.meas p _).div_const _)
  apply measurable_series m
  intro x
  apply Summable.of_nonneg_of_le
    ((F.atPoint x).part_nonneg d (L.atPoint x)) _ ((F.atPoint x).score_summable d hd)
  exact fun p => ((F.atPoint x).part_le d (L.atPoint x) p).trans
    (mul_le_of_le_one_right ((F.atPoint x).score_nonneg d p)
      ((L.atPoint x).primary p).mass_le_one)

omit [Countable ι] in
theorem score_bound (x : X) (p : ι) : (F.atPoint x).score d p ≤ 1 :=
  (div_le_self (((F.atPoint x).primary p).nonneg 1)
    (show (1:ℝ) ≤ d p by exact_mod_cast hd p)).trans (((F.atPoint x).primary p).bound 1)

variable [Nonempty ι] (μ : Measure X) [IsFiniteMeasure μ]

theorem compare_int (L : Family X ι) : Integrable (F.compare d L) μ := by
  apply (integrable_const (1:ℝ)).mono' (F.compare_meas d hd L).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  obtain ⟨p,_,_,hm⟩ := (F.atPoint x).optimum d hd
  have hn : 0 ≤ F.compare d L x :=
    tsum_nonneg ((F.atPoint x).part_nonneg d (L.atPoint x))
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact (hm (L.atPoint x)).trans (F.score_bound d hd x p)

theorem agreement_optimal :
    ∃ f : X → ι, ∃ hf : Fibres f,
      (∀ x, F.compare d (picked f hf) x = (F.atPoint x).score d (f x)) ∧
      (∀ x i, (F.atPoint x).score d i ≤ (F.atPoint x).score d (f x)) ∧
      ∀ L : Family X ι, (∫ x, F.compare d L x ∂μ) ≤ ∫ x, F.compare d (picked f hf) x ∂μ := by
  obtain ⟨f,hf,hmax,_⟩ := F.best d hd
  have e (x : X) : F.compare d (picked f hf) x = (F.atPoint x).score d (f x) := by
    simp [compare,picked,Law.companion_probe,Law.score]
  refine ⟨f,hf,e,hmax,?_⟩
  intro L
  apply integral_mono (F.compare_int d hd μ L) (F.compare_int d hd μ _)
  intro x
  rw [e]
  exact (F.atPoint x).agreement_le d _ _ (hmax x)

variable [DecidableEq ι] (a : ℕ)
omit [Nonempty ι] [Countable ι] in
theorem reward_bound (m : Multiset ι) (x : X) : F.reward d a m x ≤ (m.card:ℝ) := by
  have h (i k) : ((F.atPoint x).primary i).step (k/(a*d i)) / (d i:ℝ) ≤ 1 :=
    (((F.atPoint x).prices d a hd).anti i (Nat.zero_le k)).trans
      (by simpa only [Law.prices,Profile.slope,Nat.zero_div,Profile.step,Profile.zero,
        sub_zero,zero_add,Law.score] using F.score_bound d hd x i)
  apply le_trans (b := ∑ p ∈ m.toFinset, (m.count p:ℝ))
  · apply sum_le_sum
    intro i _
    exact (sum_le_sum (s := Finset.range (m.count i)) (fun k _ => h i k)).trans_eq (by simp)
  rw [← Nat.cast_sum,Multiset.toFinset_sum_count_eq]

theorem schedule_int (h : ℕ) :
    ∃ f : X → Multiset ι, Fibres f ∧
      (∀ x, (f x).card = h ∧ ((F.atPoint x).prices d a hd).Top (f x)) ∧
      Integrable (fun x => F.reward d a (f x) x) μ := by
  obtain ⟨f,hf,ht,m⟩ := F.schedule d hd a h
  refine ⟨f,hf,ht,(integrable_const (h:ℝ)).mono' m.aestronglyMeasurable ?_⟩
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (F.reward_nonneg d a (f x) x)]
  exact (F.reward_bound d hd a (f x) x).trans_eq (congrArg Nat.cast (ht x).1)

end Family
end Graviterra.Primary

#print axioms Graviterra.Primary.Family.agreement_optimal
#print axioms Graviterra.Primary.Family.schedule_int
