import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The sign of the tilted integral

We use the second integral in (6) as the starting point. The index type ι is the
prefix. All its loads are nonzero. Lebesgue measure on the entire product is used
throughout. No joint probability measure for the incompatible family is used.
-/

noncomputable section
open MeasureTheory Filter Real
namespace GaussianNoise.Sign

variable {ι : Type*} [Fintype ι]

def load (u x : ι → ℝ) : ℝ := ∑ i, u i * x i

def size (u x : ι → ℝ) : ℝ := ∑ i, |u i * x i|

/-- An integrable product envelope, by shells of polynomial volume.
This proof applies to nonuniform loads and an arbitrary finite index type. -/
theorem envelope_integrable {u : ι → ℝ} (hu : ∀ i, u i ≠ 0) :
    Integrable (fun x => exp (-size u x)) := by
  let box (n : ℕ) := Set.Icc (fun i => -((n : ℝ) / |u i|)) (fun i => (n : ℝ) / |u i|)
  let S (n : ℕ) := box n ∩ {x | (n : ℝ) - 1 ≤ size u x}
  have cover : (⋃ n, S n) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨⌈size u x⌉₊, ?_⟩
    have hs : 0 ≤ size u x := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hn := Nat.ceil_lt_add_one hs
    have bound (i : ι) : |x i| ≤ (⌈size u x⌉₊ : ℝ) / |u i| := by
      apply (le_div_iff₀ (abs_pos.mpr (hu i))).mpr
      rw [mul_comm, ← abs_mul]
      exact (Finset.single_le_sum (f := fun i => |u i * x i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (Nat.le_ceil _)
    exact ⟨⟨fun i => (abs_le.mp (bound i)).1, fun i => (abs_le.mp (bound i)).2⟩,
      show (⌈size u x⌉₊ : ℝ) - 1 ≤ size u x by linarith⟩
  have vol (n : ℕ) : volume.real (box n) =
      (n : ℝ) ^ Fintype.card ι * ∏ i, (2 / |u i|) := by
    have ord : (fun i => -((n : ℝ) / |u i|)) ≤ fun i => (n : ℝ) / |u i| :=
      fun i => neg_le_self (by positivity)
    rw [measureReal_def, Real.volume_Icc_pi_toReal ord]
    calc
      _ = ∏ i, (n : ℝ) * (2 / |u i|) := by
        apply Finset.prod_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  rw [← integrableOn_univ, ← cover]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro n
    have hc : Continuous (fun x => exp (-size u x)) := by unfold size; fun_prop
    exact (hc.continuousOn.integrableOn_compact
      (show IsCompact (box n) from isCompact_Icc)).mono_set Set.inter_subset_left
  · have hsum := (Real.summable_pow_mul_exp_neg_nat_mul (Fintype.card ι)
        (show (0 : ℝ) < 1 by norm_num)).mul_left (exp 1 * ∏ i, (2 / |u i|))
    refine hsum.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro n
    have hsub : S n ⊆ box n := Set.inter_subset_left
    have hfin : volume (box n) < ⊤ := measure_Icc_lt_top
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply le_trans (norm_setIntegral_le_of_norm_le_const
      (C := exp (1 - n)) ((measure_mono hsub).trans_lt hfin) ?_)
    · apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin.ne) (exp_pos _).le)
      rw [vol, show 1 - (n : ℝ) = 1 + -1 * n by ring, exp_add]
      exact le_of_eq (by ring)
    · intro x hx
      have hx' : (n : ℝ) - 1 ≤ size u x := hx.2
      rw [norm_norm, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
      linarith

#print axioms envelope_integrable

/-- Any simultaneous one-sided exponential bounds give a product envelope
for the weighted integrand. No independence assumption is needed. -/
theorem envelope_bound {u x : ι → ℝ} {A q : ℝ} (hA : 0 ≤ A)
    (h0 : q ≤ A) (ht : ∀ i, q ≤ A * exp (-(2 * Fintype.card ι : ℝ) * (u i * x i))) :
    exp (load u x) * q ≤ A * exp (-size u x) := by
  by_cases hp : ∀ i, u i * x i ≤ 0
  · have he : load u x = -size u x := by
      simp [size, load, abs_of_nonpos (hp _), Finset.sum_neg_distrib]
    rw [he, mul_comm A]
    exact mul_le_mul_of_nonneg_left h0 (exp_pos _).le
  push Not at hp
  obtain ⟨j, hj⟩ := hp
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => u i * x i) ⟨j, Finset.mem_univ j⟩
  have hip : 0 < u i * x i := hj.trans_le (hi j (Finset.mem_univ j))
  have hsum : load u x + size u x ≤ (2 * Fintype.card ι : ℝ) * (u i * x i) := by
    unfold load size
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _k : ι, 2 * (u i * x i) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rcases le_total (u k * x k) 0 with hk' | hk'
        · rw [abs_of_nonpos hk']; linarith
        · rw [abs_of_nonneg hk']; linarith [hi k hk]
      _ = _ := by simp; ring
  apply le_trans (mul_le_mul_of_nonneg_left (ht i) (exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hA

#print axioms envelope_bound

/-- A cube of volume one arbitrarily far along one favorable direction.
The same cube works for every sufficiently large tilt. -/
theorem favorable_cube {u : ι → ℝ} {j : ι} (hj : u j < 0) (h K : ℝ) :
    ∃ a : ι → ℝ, ∀ x ∈ Set.Icc (fun i => a i - 1) a,
      (∀ i, x i ≤ -h) ∧ K ≤ load u x := by
  classical
  let L := K + ∑ i, |u i| - load u (fun _ => -h)
  let r := max 0 (L / -u j)
  have hr : 0 ≤ r := le_max_left _ _
  have hl : L ≤ r * -u j := (div_le_iff₀ (neg_pos.mpr hj)).mp (le_max_right _ _)
  let a (i : ι) := -h - if i = j then r else 0
  have ha : load u a = load u (fun _ => -h) + r * -u j := by
    simp [load, a, mul_sub, Finset.sum_sub_distrib, mul_ite]; ring
  refine ⟨a, fun x hx => ⟨fun i => (hx.2 i).trans (sub_le_self _ ?_), ?_⟩⟩
  · split <;> simp [hr]
  have b : load u a ≤ load u x + ∑ i, |u i| := by
    unfold load
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hlx : a i - 1 ≤ x i := hx.1 i
    have hux : x i ≤ a i := hx.2 i
    rcases le_total 0 (u i) with hi | hi
    · rw [abs_of_nonneg hi]
      linarith [mul_le_mul_of_nonneg_left hlx hi]
    · exact le_trans (mul_le_mul_of_nonpos_left hux hi) (le_add_of_nonneg_right (abs_nonneg _))
  unfold L at hl
  linarith

#print axioms favorable_cube

/-- Global sign criterion. The weighted contribution of the favorable region
eventually exceeds every fixed bound, including the entire opposite tail. -/
theorem tilted_diverges {u : ι → ℝ} (hu : ∀ i, u i ≠ 0) {j : ι} (hj : u j < 0)
    (J : ℝ → (ι → ℝ) → ℝ) {A δ ε h : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hε : 0 < ε)
    (hint : ∀ t, 0 < t → Integrable (fun x => exp (load u x) * J t x))
    (htail : ∀ t, 0 < t → ∀ x, exp (load u x) * (-J t x) ≤ A * exp (-size u x))
    (hgate : ∀ t, 0 < t → ∀ x, (∀ i, x i ≤ -h) → -ε * t < ∑ i, x i → δ ≤ J t x) :
    Tendsto (fun t => ∫ x, exp (load u x) * J t x) atTop atTop := by
  let g (x : ι → ℝ) := A * exp (-size u x)
  have hg : Integrable g := (envelope_integrable hu).const_mul A
  have hgn (x) : 0 ≤ g x := mul_nonneg hA (exp_pos _).le
  apply tendsto_atTop.mpr
  intro B
  let c := B + ∫ x, g x
  obtain ⟨a, ha⟩ := favorable_cube hj h (c / δ)
  let b := fun i => a i - 1
  have hvol : volume.real (Set.Icc b a) = 1 := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal (show b ≤ a from
      fun i => sub_le_self _ zero_le_one)]
    simp [b]
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-(∑ i, b i) / ε)]
    with t ht htb
  have ht' : -ε * t < ∑ i, b i := by linarith [(div_lt_iff₀ hε).mp htb]
  let f (x : ι → ℝ) := exp (load u x) * J t x
  have hf : Integrable f := hint t ht
  have hfg : Integrable (fun x => f x + g x) := hf.add hg
  have pos (x : ι → ℝ) : 0 ≤ f x + g x := by
    unfold f g
    linarith [htail t ht x]
  have lower (x) (hx : x ∈ Set.Icc b a) : c ≤ f x + g x := by
    obtain ⟨hlo, hload⟩ := ha x hx
    have hd := hgate t ht x hlo (ht'.trans_le (Finset.sum_le_sum fun i _ => hx.1 i))
    apply le_add_of_le_of_nonneg _ (hgn _)
    exact le_trans ((div_le_iff₀ hδ).mp
      (hload.trans (by linarith [Real.add_one_le_exp (load u x)] : load u x ≤ exp (load u x))))
      (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
  have bound := (setIntegral_ge_of_const_le_real measurableSet_Icc measure_Icc_lt_top.ne
    lower hfg.integrableOn).trans (setIntegral_le_integral hfg (ae_of_all _ pos))
  rw [hvol, mul_one, integral_add hf hg] at bound
  exact le_of_add_le_add_right bound

#print axioms tilted_diverges

/-- The alternating sum in (6). The set of positive loads is implicit in
each tilted rank. Thus F T is the rank for P ∪ T in the paper. -/
def hitsMisses (N : Finset ι) (F : Finset ι → ℝ) :=
  ∑ T ∈ N.powerset, (-1 : ℝ) ^ T.card * F T

/-- This is minus J, with the full rank entering with positive coefficient. -/
def opposed (N : Finset ι) (F : Finset ι → ℝ) :=
  (-1 : ℝ) ^ N.card * hitsMisses N F

omit [Fintype ι] in
theorem bound_rows {N : Finset ι} {F : Finset ι → ℝ} {D : ℝ}
    (h : ∀ T ⊆ N, |F T| ≤ D) : opposed N F ≤ N.powerset.card * D := by
  unfold opposed hitsMisses
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _T ∈ N.powerset, D := by
      refine Finset.sum_le_sum fun T hT => (le_abs_self _).trans ?_
      simpa [abs_mul] using h T (Finset.mem_powerset.mp hT)
    _ = _ := by simp

#print axioms bound_rows

omit [Fintype ι] in
/-- Pairing at a negative coordinate gives a uniform tail bound when g = 0,
and a strict lower bound on J when the full rank is separated by g > 0. -/
theorem bound_pairs [DecidableEq ι] {N : Finset ι} {F : Finset ι → ℝ}
    {i : ι} (hi : i ∈ N) {D g : ℝ} (hD : 0 ≤ D)
    (hfull : g - D ≤ F (N.erase i) - F N)
    (hproper : ∀ T ⊆ N.erase i, T ≠ N.erase i → |F T - F (insert i T)| ≤ D) :
    opposed N F ≤ N.powerset.card * D - g := by
  let S := N.erase i
  have hn : i ∉ S := Finset.notMem_erase i N
  have hs : insert i S = N := Finset.insert_erase hi
  have hc : N.card = S.card + 1 := by rw [← hs, Finset.card_insert_of_notMem hn]
  have pair : opposed N F = ∑ T ∈ S.powerset,
      (-1 : ℝ) ^ N.card * ((-1 : ℝ) ^ T.card * (F T - F (insert i T))) := by
    unfold opposed hitsMisses
    rw [← Finset.mul_sum, show N.powerset = (insert i S).powerset by rw [hs],
      Finset.sum_powerset_insert hn, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro T ht
    rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.mem_powerset.mp ht) hn),
      pow_succ]
    ring
  rw [pair]
  calc
    _ ≤ ∑ T ∈ S.powerset, (D - if T = S then g else 0) := by
      refine Finset.sum_le_sum fun T ht => ?_
      by_cases he : T = S
      · subst T
        have hsq : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by
          rw [← mul_pow]; simp
        rw [if_pos rfl, hs, hc, pow_succ]
        change g - D ≤ F S - F N at hfull
        rw [show (-1 : ℝ) ^ S.card * -1 * ((-1 : ℝ) ^ S.card * (F S - F N)) =
          - ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) * (F S - F N) by ring, hsq]
        linarith
      · rw [if_neg he, sub_zero]
        apply le_trans (le_abs_self _)
        simpa [abs_mul] using hproper T (Finset.mem_powerset.mp ht) he
    _ = S.powerset.card * D - g := by
      rw [Finset.sum_sub_distrib]; simp
    _ ≤ _ := by
      have hcard : S.powerset.card ≤ N.powerset.card :=
        Finset.card_le_card (Finset.powerset_mono.mpr (Finset.erase_subset _ _))
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD) _

#print axioms bound_pairs

variable [DecidableEq ι]

/-- A single tail rate per coordinate suffices. The extra factor two
leaves exponential decay after the change of measure. -/
def tail (u x : ι → ℝ) (i : ι) :=
  exp (-(2 * Fintype.card ι : ℝ) * (u i * x i))

/-- Hypotheses on individual tilted rows from (4), before inclusion-exclusion.
The one-sided bounds are Chernoff bounds at a single finite rate. For fixed
positive tilt the integral in (6) is assumed absolutely convergent. -/
structure Rows (u : ι → ℝ) (N : Finset ι) (F : ℝ → (ι → ℝ) → Finset ι → ℝ)
    (C : ℝ) : Prop where
  loads : ∀ i, u i ≠ 0
  misses : ∀ i, i ∈ N ↔ u i < 0
  large : 1 ≤ C
  range : ∀ t, 0 < t → ∀ x T, T ⊆ N → |F t x T| ≤ 1
  mono : ∀ t, 0 < t → ∀ x i, i ∈ N → F t x N ≤ F t x (N.erase i)
  hits : ∀ t, 0 < t → ∀ x i, i ∉ N → ∀ T ⊆ N, |F t x T| ≤ C * tail u x i
  loss : ∀ t, 0 < t → ∀ x i, i ∈ N → ∀ T ⊆ N.erase i, T ≠ N.erase i →
    |F t x T - F t x (insert i T)| ≤ C * tail u x i
  close : ∀ D, 0 < D → ∃ h, ∀ t, 0 < t → ∀ x, (∀ i, x i ≤ -h) →
    ∀ T ⊆ N, T ≠ N → 1 - D ≤ F t x T
  converges : ∀ t, 0 < t → Integrable (fun x => exp (load u x) * hitsMisses N (F t x))

variable {u : ι → ℝ} {N : Finset ι} {F : ℝ → (ι → ℝ) → Finset ι → ℝ} {C : ℝ}

theorem Rows.uniform_bound (H : Rows u N F C) {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    exp (load u x) * opposed N (F t x) ≤
      N.powerset.card * C * exp (-size u x) := by
  have hC : 0 ≤ C := zero_le_one.trans H.large
  apply envelope_bound (by positivity)
  · exact (bound_rows (H.range t ht x)).trans
      (mul_le_mul_of_nonneg_left H.large (by positivity))
  intro i
  rw [mul_assoc]
  by_cases hi : i ∈ N
  · have hD : 0 ≤ C * tail u x i := mul_nonneg hC (exp_pos _).le
    have hfull : 0 - C * tail u x i ≤ F t x (N.erase i) - F t x N := by
      linarith [H.mono t ht x i hi]
    simpa [sub_zero, tail] using bound_pairs hi hD hfull (H.loss t ht x i hi)
  exact bound_rows (H.hits t ht x i hi)

#print axioms Rows.uniform_bound

theorem Rows.low_thresholds (H : Rows u N F C) {j : ι} (hj : j ∈ N)
    {g : ℝ} (hg : 0 < g) :
    ∃ h, ∀ t, 0 < t → ∀ x, (∀ i, x i ≤ -h) → F t x N ≤ 1 - g →
      g / 2 ≤ -opposed N (F t x) := by
  have hc : (0 : ℝ) < N.powerset.card := by rw [Finset.card_powerset]; positivity
  let D := g / 2 / N.powerset.card
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨h, hclose⟩ := H.close D hD
  refine ⟨h, fun t ht x hx hgap => ?_⟩
  have hnear := hclose t ht x hx
  have hne : ∀ T ⊆ N.erase j, T ≠ N := by
    rintro T hT rfl
    exact Finset.notMem_erase _ _ (hT hj)
  have hfull : g - D ≤ F t x (N.erase j) - F t x N := by
    linarith [hnear _ (Finset.erase_subset _ _) (hne _ (Finset.Subset.refl _))]
  have pair : ∀ T ⊆ N.erase j, T ≠ N.erase j →
      |F t x T - F t x (insert j T)| ≤ D := by
    intro T hT he
    have hs := hT.trans (Finset.erase_subset j N)
    have hi := Finset.insert_subset hj hs
    have hnt : j ∉ T := Finset.notMem_mono hT (Finset.notMem_erase _ _)
    have hni : insert j T ≠ N := by
      intro eq
      apply he
      rw [← eq, Finset.erase_insert hnt]
    have hn1 := hnear T hs (hne _ hT)
    have hn2 := hnear _ hi hni
    have hu1 := le_trans (le_abs_self _) (H.range t ht x T hs)
    have hu2 := le_trans (le_abs_self _) (H.range t ht x _ hi)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcount : N.powerset.card * D = g / 2 := mul_div_cancel₀ _ hc.ne'
  linarith [bound_pairs hj hD.le hfull pair]

#print axioms Rows.low_thresholds

/-- Conditional sign theorem for any number of misses, starting with the
rows from (4) and the observer gap from (5). The signed integral diverges
before multiplication by the positive prefactor in (6). -/
theorem Rows.sign_limit (H : Rows u N F C) (hne : N.Nonempty)
    {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g)
    (hgap : ∀ t, 0 < t → ∀ x, -ε * t < ∑ i, x i → F t x N ≤ 1 - g) :
    Tendsto (fun t => (-1 : ℝ) ^ (N.card + 1) *
      ∫ x, exp (load u x) * hitsMisses N (F t x)) atTop atTop := by
  obtain ⟨j, hj⟩ := hne
  obtain ⟨h, hh⟩ := H.low_thresholds hj hg
  have hC := H.large
  have hA : 0 ≤ N.powerset.card * C := mul_nonneg (by positivity) (zero_le_one.trans hC)
  have hid (t : ℝ) (x : ι → ℝ) : exp (load u x) * -opposed N (F t x) =
      (-1 : ℝ) ^ (N.card + 1) * (exp (load u x) * hitsMisses N (F t x)) := by
    rw [opposed, pow_succ]; ring
  simp_rw [← integral_const_mul, ← hid]
  refine tilted_diverges (h := h) H.loads ((H.misses j).mp hj) (fun t x => -opposed N (F t x))
    hA (half_pos hg) hε ?_ ?_ ?_
  · intro t ht
    simp_rw [hid]
    exact (H.converges t ht).const_mul _
  · intro t ht x
    rw [neg_neg]
    exact H.uniform_bound ht x
  · exact fun t ht x hx hb => hh t ht x hx (hgap t ht x hb)

#print axioms Rows.sign_limit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {cov : Ω → ℝ} {B : ℝ}

/-- Input from the tilted pair mixture. The conditional survival of L
above its shifted mean is at most one half, also when its variance is zero.
The bound by the mixture comes from inclusion in the cut of the sum.
No positivity of the mass above B is assumed. -/
structure Observer (μ : Measure Ω) (cov : Ω → ℝ) (B : ℝ)
    (full : ℝ → (ι → ℝ) → ℝ) : Prop where
  measurable : Measurable cov
  integrable : Integrable cov μ
  strict : B < ∫ ω, cov ω ∂μ
  mixture : ∀ t, 0 < t → ∀ x, ∃ p : Ω → ℝ, Integrable p μ ∧
    full t x ≤ (∫ ω, p ω ∂μ) ∧ (∀ ω, p ω ≤ 1) ∧
    (∀ ω, -t * cov ω < (∑ i, x i) - t * B → p ω ≤ 1 / 2)

omit [DecidableEq ι] in
/-- Equation (5) follows from the strict mean covariance gap, including
when some mixture components have degenerate conditional laws. -/
theorem Observer.gap {full : ℝ → (ι → ℝ) → ℝ}
    (O : Observer μ cov B full) :
    ∃ ε g : ℝ, 0 < ε ∧ 0 < g ∧
      ∀ t, 0 < t → ∀ x, -ε * t < ∑ i, x i → full t x ≤ 1 - g := by
  let ε := ((∫ ω, cov ω ∂μ) - B) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr O.strict)
  let S := {ω | B + ε ≤ cov ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const O.measurable
  have hμ : 0 < μ.real S := by
    by_contra! h
    have hz := (measureReal_eq_zero_iff (measure_ne_top μ S)).mp
      (le_antisymm h measureReal_nonneg)
    have ha : ∀ᵐ ω ∂μ, cov ω ≤ B + ε :=
      (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ ho => le_of_not_ge ho
    have hi := integral_mono_ae O.integrable (integrable_const (B + ε)) ha
    rw [integral_const, probReal_univ, one_smul] at hi
    unfold ε at hi
    linarith [O.strict]
  refine ⟨ε, μ.real S / 2, hε, half_pos hμ, fun t ht x hsum => ?_⟩
  obtain ⟨p, hp, hfull, hprob, hhalf⟩ := O.mixture t ht x
  let q := S.indicator (fun _ => (1 : ℝ) / 2)
  have hq : Integrable q μ := (integrable_const _).indicator hS
  have leOne : ∀ ω, p ω + q ω ≤ 1 := by
    intro ω
    by_cases hw : ω ∈ S
    · have hcov : B + ε ≤ cov ω := hw
      have hw' := hhalf ω (by linarith [mul_le_mul_of_nonneg_left hcov ht.le])
      unfold q
      rw [Set.indicator_of_mem hw]
      linarith
    · unfold q
      rw [Set.indicator_of_notMem hw, add_zero]
      exact hprob ω
  have hi := integral_mono (hp.add hq) (integrable_const (1 : ℝ)) leOne
  simp only [Pi.add_apply] at hi
  rw [integral_add hp hq, integral_const, probReal_univ, one_smul] at hi
  unfold q at hi
  rw [integral_indicator_const _ hS, smul_eq_mul] at hi
  linarith

#print axioms Observer.gap

/-- The right hand side of (6), with b the vector of pair moments and v
the variance of the final observer. -/
def tiltedTransform (u b : ι → ℝ) (v : ℝ) (N : Finset ι)
    (F : ℝ → (ι → ℝ) → Finset ι → ℝ) (t : ℝ) :=
  exp (t ^ 2 * v / 2 - t * load u b) * (∏ i, |u i|) *
    ∫ x, exp (load u x) * hitsMisses N (F t x)

/-- The eventual alternating sign for (6). The proof works for any nonempty N
satisfying the stated hypotheses. In the paper the inputs are available for
at least two negative prefix loads. -/
theorem eventual_sign (H : Rows u N F C) (hne : N.Nonempty) {b : ι → ℝ}
    (O : Observer μ cov (∑ i, b i) (fun t x => F t x N)) (v : ℝ) :
    ∀ᶠ t in atTop, 0 < (-1 : ℝ) ^ (N.card + 1) * tiltedTransform u b v N F t := by
  obtain ⟨ε, g, hε, hg, hgap⟩ := O.gap
  filter_upwards [(H.sign_limit hne hε hg hgap).eventually (eventually_gt_atTop 0)]
    with t ht
  unfold tiltedTransform
  rw [mul_left_comm]
  exact mul_pos (mul_pos (exp_pos _) (Finset.prod_pos fun i _ => abs_pos.mpr (H.loads i))) ht

#print axioms eventual_sign

/-- Exactly two negative prefix loads and a negative observer load give the
negative witness. There is no bound on the number of positive loads. -/
theorem three_negative (H : Rows u N F C) (hN : N.card = 2) {b : ι → ℝ}
    (O : Observer μ cov (∑ i, b i) (fun t x => F t x N)) (v : ℝ) :
    ∀ᶠ t in atTop, 0 < t ∧ tiltedTransform u b v N F t < 0 := by
  have hne := Finset.card_pos.mp (show 0 < N.card by rw [hN]; decide)
  filter_upwards [eventually_gt_atTop 0, eventual_sign H hne O v] with t ht hs
  rw [hN] at hs
  norm_num at hs
  exact ⟨ht, hs⟩

#print axioms three_negative

end GaussianNoise.Sign
