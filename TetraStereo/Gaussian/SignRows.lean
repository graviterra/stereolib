import TetraStereo.Gaussian.Sign
import Mathlib.MeasureTheory.Measure.Prod

/-!
# From the ordinary prefix law to tilted row bounds

For a compatible prefix its centered score vector has an ordinary joint law ν.
After tilting, the proper rows of (4) still come from this one law. We need
only finitely many one-dimensional exponential moments of ν. The last row
need not come from ν. In fact no joint law with the observer is assumed.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace GaussianNoise.Sign

variable {ι : Type*} [Fintype ι]

def cuts (N T : Finset ι) (x : ι → ℝ) : Set (ι → ℝ) :=
  {z | ∀ i, i ∉ N ∨ i ∈ T → x i ≤ z i}

theorem cuts_measurable (N T : Finset ι) (x : ι → ℝ) : MeasurableSet (cuts N T x) := by
  unfold cuts
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_pi_apply _)

#print axioms cuts_measurable

variable {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]

/-- Continuity from below gives a single lower threshold for all proper rows,
without a density assumption. -/
theorem almost_sure_hits (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    {D : ℝ} (hD : 0 < D) :
    ∃ h, ∀ x : ι → ℝ, (∀ i, x i ≤ -h) → ∀ N T, 1 - D ≤ ν.real (cuts N T x) := by
  let S := fun h : ℝ => {z : ι → ℝ | ∀ i, -h ≤ z i}
  have hm : Monotone S := fun _ _ hab _ hz i => (neg_le_neg hab).trans (hz i)
  have hc : ⋃ n, S n = Set.univ := by
    refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ?_
    have he : ∀ᶠ h : ℝ in atTop, ∀ i, -h ≤ z i :=
      eventually_all.mpr fun i => (eventually_ge_atTop (-z i)).mono fun _ ha => by linarith
    exact he.exists
  have ht : Tendsto (fun n => ν.real (S n)) atTop (𝓝 1) := by
    have hν := tendsto_measure_iUnion_atTop (μ := ν) hm
    rw [hc] at hν
    simpa [measureReal_def] using (ENNReal.tendsto_toReal (measure_ne_top ν Set.univ)).comp hν
  obtain ⟨h, hh⟩ := (ht.eventually (lt_mem_nhds (show 1 - D < 1 by linarith))).exists
  exact ⟨h, fun _ hx _ _ => le_trans (le_of_lt hh)
    (measureReal_mono (show S h ⊆ _ from fun _ hz i _ => (hx i).trans (hz i)))⟩

#print axioms almost_sure_hits

def rate (u : ι → ℝ) (i : ι) : ℝ := 2 * Fintype.card ι * u i

def momentBound (ν : Measure (ι → ℝ)) (u : ι → ℝ) :=
  1 + ∑ i, |∫ z, exp (rate u i * z i) ∂ν|

theorem momentBound_large (ν : Measure (ι → ℝ)) (u : ι → ℝ) : 1 ≤ momentBound ν u :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

#print axioms momentBound_large

variable {u x : ι → ℝ} {i : ι} {N : Finset ι}

/-- Chernoff at the rate dictated by the product envelope. -/
theorem small_event {s : Set (ι → ℝ)} (hs : MeasurableSet s)
    (hm : Integrable (fun z : ι → ℝ => exp (rate u i * z i)) ν)
    (h : ∀ z ∈ s, rate u i * x i ≤ rate u i * z i) :
    ν.real s ≤ momentBound ν u * tail u x i := by
  have lower := setIntegral_ge_of_const_le_real hs (measure_ne_top ν s)
    (fun z hz => exp_le_exp.mpr (h z hz)) hm.integrableOn
  have nonneg : 0 ≤ᵐ[ν] (fun z => exp (rate u i * z i)) :=
    ae_of_all _ fun _ => (exp_pos _).le
  have upper := lower.trans (setIntegral_le_integral hm nonneg)
  have htotal : (∫ z, exp (rate u i * z i) ∂ν) ≤ momentBound ν u := by
    apply le_trans (le_abs_self _)
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := fun k => |∫ z, exp (rate u k * z k) ∂ν|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rw [show tail u x i = (exp (rate u i * x i))⁻¹ by
    unfold tail rate
    rw [← exp_neg]; congr 1; ring, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact upper.trans htotal

#print axioms small_event

theorem hit_probability (hi : i ∉ N)
    (hm : Integrable (fun z : ι → ℝ => exp (rate u i * z i)) ν)
    (hu : 0 ≤ u i) (T : Finset ι) :
    ν.real (cuts N T x) ≤ momentBound ν u * tail u x i :=
  small_event (cuts_measurable _ _ _) hm fun _ hz =>
    mul_le_mul_of_nonneg_left (hz i (.inl hi)) (by unfold rate; positivity)

#print axioms hit_probability

variable [DecidableEq ι]

theorem loss_probability (hm : Integrable (fun z : ι → ℝ => exp (rate u i * z i)) ν)
    (hu : u i < 0) (N T : Finset ι) :
    |ν.real (cuts N T x) - ν.real (cuts N (insert i T) x)| ≤ momentBound ν u * tail u x i := by
  have hs : cuts N (insert i T) x ⊆ cuts N T x := fun _ hz j hj =>
    hz j (hj.imp_right (Finset.mem_insert_of_mem))
  rw [← measureReal_diff hs (cuts_measurable _ _ _), abs_of_nonneg measureReal_nonneg]
  apply small_event ((cuts_measurable _ _ _).diff (cuts_measurable _ _ _)) hm
  intro z hz
  have hzi : z i ≤ x i := by
    by_contra! hc
    apply hz.2
    rintro j (hj | hj)
    · exact hz.1 j (.inl hj)
    rcases Finset.mem_insert.mp hj with rfl | hT
    · exact hc.le
    exact hz.1 j (.inr hT)
  exact mul_le_mul_of_nonpos_left hzi
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu.le)

#print axioms loss_probability

omit [DecidableEq ι] in
theorem cuts_probability_measurable (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (N T : Finset ι) : Measurable (fun x => ν.real (cuts N T x)) := by
  have hm : MeasurableSet {p : (ι → ℝ) × (ι → ℝ) |
      ∀ i, i ∉ N ∨ i ∈ T → p.1 i ≤ p.2 i} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_pi_apply _).comp measurable_fst)
        ((measurable_pi_apply _).comp measurable_snd)
  exact (measurable_measure_prodMk_left (ν := ν) hm).ennreal_toReal

#print axioms cuts_probability_measurable

omit [Fintype ι] in
/-- Absolute bound using all paired differences at a fixed tilt.
Unlike the bound in Sign.bound_pairs, the constant may depend on t. -/
theorem paired_absolute {f : Finset ι → ℝ} {D : ℝ} (hD : 0 ≤ D) (hi : i ∈ N)
    (h : ∀ T ⊆ N.erase i, |f T - f (insert i T)| ≤ D) :
    |hitsMisses N f| ≤ N.powerset.card * D := by
  have aux (q : Finset ι → ℝ) (hq : ∀ T ⊆ N.erase i, |q T - q (insert i T)| ≤ D) :
      opposed N q ≤ N.powerset.card * D := by
    have h0 := (abs_le.mp (hq _ (Finset.Subset.refl _))).1
    rw [Finset.insert_erase hi, ← zero_sub] at h0
    simpa only [sub_zero] using bound_pairs hi hD h0 (fun T hT _ => hq T hT)
  have hneg := aux (fun T => -f T) (fun T hT => by
    rw [neg_sub_neg, abs_sub_comm]; exact h T hT)
  have hid : opposed N (fun T => -f T) = -opposed N f := by
    simp [opposed, hitsMisses, Finset.sum_neg_distrib]
  rw [hid] at hneg
  have hab := abs_le.mpr ⟨neg_le.mp hneg, aux f h⟩
  simpa [opposed, abs_mul] using hab

#print axioms paired_absolute

omit [Fintype ι] [DecidableEq ι] in
theorem rows_absolute {f : Finset ι → ℝ} {D : ℝ}
    (h : ∀ T ⊆ N, |f T| ≤ D) :
    |hitsMisses N f| ≤ N.powerset.card * D := by
  unfold hitsMisses
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _T ∈ N.powerset, D := Finset.sum_le_sum fun T ht => by
      simpa [abs_mul] using h T (Finset.mem_powerset.mp ht)
    _ = _ := by simp

#print axioms rows_absolute

/-- Absolute convergence from separate tail estimates, allowing different
constants at different tilts. Applies as well to the integral in (3). -/
theorem weighted_integrable {G : (ι → ℝ) → Finset ι → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (hu : ∀ i, u i ≠ 0) (hm : ∀ T ⊆ N, Measurable (fun x => G x T))
    (hr : ∀ x T, T ⊆ N → |G x T| ≤ 1)
    (hhit : ∀ x i, i ∉ N → ∀ T ⊆ N, |G x T| ≤ A * tail u x i)
    (hloss : ∀ x i, i ∈ N → ∀ T ⊆ N.erase i,
      |G x T - G x (insert i T)| ≤ A * tail u x i) :
    Integrable (fun x => exp (load u x) * hitsMisses N (G x)) := by
  have hA' := zero_le_one.trans hA
  refine ((envelope_integrable hu).const_mul (N.powerset.card * A)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul (by unfold load; fun_prop)
    unfold hitsMisses
    exact Finset.measurable_sum _ fun T hT =>
      measurable_const.mul (hm T (Finset.mem_powerset.mp hT))
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  apply envelope_bound (by positivity)
  · exact (rows_absolute (hr x)).trans (mul_le_mul_of_nonneg_left hA (by positivity))
  intro i
  rw [mul_assoc]
  by_cases hi : i ∈ N
  · exact paired_absolute (mul_nonneg hA' (exp_pos _).le) hi (hloss x i hi)
  exact rows_absolute (hhit x i hi)

#print axioms weighted_integrable

/-- Conditions on the tilted data. All proper rows are upper probabilities of
the same centered prefix law. At the final step only a measurable rank, its
monotonicity and a one-coordinate bound at each fixed t are required.
There is no uniformity requirement on the last constant. -/
structure Prefix (ν : Measure (ι → ℝ)) (u : ι → ℝ) (N : Finset ι)
    (F : ℝ → (ι → ℝ) → Finset ι → ℝ) : Prop where
  loads : ∀ i, u i ≠ 0
  misses : ∀ i, i ∈ N ↔ u i < 0
  moments : ∀ i, Integrable (fun z => exp (rate u i * z i)) ν
  proper : ∀ t, 0 < t → ∀ x T, T ⊆ N → T ≠ N → F t x T = ν.real (cuts N T x)
  measurable : ∀ t, 0 < t → Measurable (fun x => F t x N)
  nonnegative : ∀ t, 0 < t → ∀ x, 0 ≤ F t x N
  mono : ∀ t, 0 < t → ∀ x i, i ∈ N → F t x N ≤ F t x (N.erase i)
  fixedTail : ∀ t, 0 < t → ∃ A : ℝ, ∀ x i, i ∈ N →
    F t x (N.erase i) - F t x N ≤ A * tail u x i

variable {F : ℝ → (ι → ℝ) → Finset ι → ℝ}

/-- All the row hypotheses, including absolute convergence in the full
product space, follow from the ordinary prefix law and the last-rank bounds. -/
theorem Prefix.rows (H : Prefix ν u N F) (hne : N.Nonempty) :
    Rows u N F (momentBound ν u) := by
  obtain ⟨j, hj⟩ := hne
  have hsub (i) (hi : i ∈ N) (T) (hT : T ⊆ N.erase i) : T ≠ N := by
    rintro rfl
    exact Finset.notMem_erase _ _ (hT hi)
  have compare (t) (ht : 0 < t) (x) (T) (hT : T ⊆ N) :
      ∃ S, |F t x T| ≤ ν.real (cuts N S x) := by
    by_cases he : T = N
    · subst T
      refine ⟨N.erase j, ?_⟩
      have hm := H.mono t ht x j hj
      rw [H.proper t ht x _ (Finset.erase_subset _ _)
        (hsub j hj _ (Finset.Subset.refl _))] at hm
      rwa [abs_of_nonneg (H.nonnegative t ht x)]
    exact ⟨T, by rw [H.proper t ht x T hT he, abs_of_nonneg measureReal_nonneg]⟩
  have hr (t) (ht : 0 < t) (x) (T) (hT : T ⊆ N) : |F t x T| ≤ 1 := by
    obtain ⟨S, hS⟩ := compare t ht x T hT
    exact hS.trans measureReal_le_one
  have hhit (t) (ht : 0 < t) (x) (i) (hi : i ∉ N) (T) (hT : T ⊆ N) :
      |F t x T| ≤ momentBound ν u * tail u x i := by
    obtain ⟨S, hS⟩ := compare t ht x T hT
    exact hS.trans (hit_probability hi (H.moments i)
      (not_lt.mp (mt (H.misses i).mpr hi)) S)
  have hloss (t) (ht : 0 < t) (x) (i) (hi : i ∈ N) (T) (hT : T ⊆ N.erase i)
      (he : T ≠ N.erase i) :
      |F t x T - F t x (insert i T)| ≤ momentBound ν u * tail u x i := by
    have hs := hT.trans (Finset.erase_subset i N)
    have hnt : i ∉ T := Finset.notMem_mono hT (Finset.notMem_erase _ _)
    have he' : insert i T ≠ N := by
      intro eq
      apply he
      rw [← eq, Finset.erase_insert hnt]
    rw [H.proper t ht x _ hs (hsub i hi _ hT),
      H.proper t ht x _ (Finset.insert_subset hi hs) he']
    exact loss_probability (H.moments i) ((H.misses i).mp hi) N T
  refine ⟨H.loads, H.misses, momentBound_large _ _, hr, H.mono, hhit, hloss, ?_, ?_⟩
  · intro D hD
    obtain ⟨h, hh⟩ := almost_sure_hits ν hD
    refine ⟨h, fun t ht x hx T hT he => ?_⟩
    rw [H.proper t ht x T hT he]
    exact hh x hx N T
  intro t ht
  obtain ⟨A, hA⟩ := H.fixedTail t ht
  let B := max (momentBound ν u) A
  have hB : momentBound ν u ≤ B := le_max_left _ _
  refine weighted_integrable ((momentBound_large ν u).trans hB) H.loads ?_ (hr t ht) ?_ ?_
  · intro T hT
    by_cases he : T = N
    · subst T
      exact H.measurable t ht
    simp_rw [H.proper t ht _ T hT he]
    exact cuts_probability_measurable ν _ _
  · exact fun x i hi T hT =>
      (hhit t ht x i hi T hT).trans (mul_le_mul_of_nonneg_right hB (exp_pos _).le)
  intro x i hi T hT
  by_cases he : T = N.erase i
  · subst T
    rw [Finset.insert_erase hi, abs_of_nonneg (sub_nonneg.mpr (H.mono t ht x i hi))]
    exact (hA x i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  exact (hloss t ht x i hi T hT he).trans (mul_le_mul_of_nonneg_right hB (exp_pos _).le)

#print axioms Prefix.rows

/-- The three-negative witness with hypotheses on the prefix law and the
pair mixture, without assuming any signed integral estimate or convergence. -/
theorem Prefix.three_negative (H : Prefix ν u N F) (hN : N.card = 2) {b : ι → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cov : Ω → ℝ}
    (O : Observer μ cov (∑ i, b i) (fun t x => F t x N)) (v : ℝ) :
    ∀ᶠ t in atTop, 0 < t ∧ tiltedTransform u b v N F t < 0 :=
  Sign.three_negative (H.rows (Finset.card_pos.mp (by rw [hN]; decide))) hN O v

#print axioms Prefix.three_negative

end GaussianNoise.Sign
