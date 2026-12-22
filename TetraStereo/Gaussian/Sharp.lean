import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The signed three-line table under independent smoothing, §§12–12.1

Coordinates are scaled so that the two scores are z ± u. The inner law is
that of u = |G| / √2. The proofs work for general laws on the positive ray.
The comparison at a single crossing avoids normalizing a tilted measure.
-/

noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace GaussianNoise.Sharp

def moment (μ : Measure ℝ) (t : ℝ) := ∫ u, exp (t * u) ∂μ

def test (t u : ℝ) := 3 * exp (t * u) - exp (3 * t * u)

/-- Twice the signed density in one fibre. The inputs a,b,c have already
been shifted by the common centre z. -/
def fibre (k : ℝ → ℝ) (a b c u : ℝ) :=
  k (a-u) * k (b+u) * k (c+u) + k (a+u) * k (b-u) * k (c+u) +
  k (a+u) * k (b+u) * k (c-u) - k (a+u) * k (b+u) * k (c+u)

def density (ν μ : Measure ℝ) (k : ℝ → ℝ) (a b c : ℝ) :=
  (∫ z, ∫ u, fibre k (a-z) (b-z) (c-z) u ∂μ ∂ν) / 2

/-- Multiplicative form of the two-sided Lipschitz bound. -/
def Growth (k : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x y, k x ≤ k y * exp (t * |x-y|)

variable {t : ℝ} {k : ℝ → ℝ} {μ ν : Measure ℝ}

def adjusted (k : ℝ → ℝ) (t x u : ℝ) := k (x+u) / exp (t*u)

theorem adjusted_antitone (hg : Growth k t) (x : ℝ) :
    Antitone (adjusted k t x) := by
  intro u v huv
  have h := hg (x+v) (x+u)
  rw [show x+v-(x+u) = v-u by ring, abs_of_nonneg (sub_nonneg.mpr huv),
    mul_sub, exp_sub, ← mul_div_assoc] at h
  unfold adjusted
  rw [div_le_div_iff₀ (exp_pos _) (exp_pos _)]
  exact (le_div_iff₀ (exp_pos _)).mp h

def factor (k : ℝ → ℝ) (t a b c u : ℝ) :=
  adjusted k t a u * adjusted k t b u * adjusted k t c u

theorem factor_antitone (hk : ∀ x, 0 ≤ k x) (hg : Growth k t) (a b c : ℝ) :
    Antitone (factor k t a b c) := by
  have hp (x u) : 0 ≤ adjusted k t x u := div_nonneg (hk _) (exp_pos _).le
  intro u v huv
  exact mul_le_mul (mul_le_mul (adjusted_antitone hg a huv)
    (adjusted_antitone hg b huv) (hp _ _) (hp _ _)) (adjusted_antitone hg c huv)
    (hp _ _) (mul_nonneg (hp _ _) (hp _ _))

theorem fibre_bound (hk : ∀ x, 0 ≤ k x) (hg : Growth k t) (a b c : ℝ)
    {u : ℝ} (hu : 0 ≤ u) : factor k t a b c u * test t u ≤ fibre k a b c u := by
  have hi (x : ℝ) : k (x+u) / exp (2*t*u) ≤ k (x-u) := by
    rw [div_le_iff₀ (exp_pos _)]
    have h := hg (x+u) (x-u)
    rwa [show x+u-(x-u) = 2*u by ring, abs_of_nonneg (by positivity),
      show t*(2*u) = 2*t*u by ring] at h
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hi a) (hk (b+u))) (hk (c+u))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hi b) (hk (a+u))) (hk (c+u))
  have h₃ := mul_le_mul_of_nonneg_left (hi c) (mul_nonneg (hk (a+u)) (hk (b+u)))
  unfold fibre
  refine le_trans (le_of_eq ?_) (sub_le_sub (add_le_add (add_le_add h₁ h₂) h₃) (le_refl _))
  unfold factor adjusted test
  rw [show 3*t*u = t*u + t*u + t*u by ring, show 2*t*u = t*u + t*u by ring,
    exp_add, exp_add]
  field_simp
  ring

/-- The exact comparison function is nonnegative to the left of the
crossing and nonpositive to the right. -/
theorem crossing (ht : 0 < t) (u : ℝ) :
    (0 ≤ test t u ↔ u ≤ log 3 / (2*t)) ∧
    (test t u ≤ 0 ↔ log 3 / (2*t) ≤ u) := by
  have he : exp (3*t*u) = exp (2*t*u) * exp (t*u) := by rw [← exp_add]; ring_nf
  unfold test
  rw [he, sub_nonneg, sub_nonpos, mul_le_mul_iff_left₀ (exp_pos _),
    mul_le_mul_iff_left₀ (exp_pos _), ← le_log_iff_exp_le (by norm_num : (0:ℝ) < 3),
    ← log_le_iff_le_exp (by norm_num : (0:ℝ) < 3), le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity), mul_comm (2*t) u]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem comparison (ht : 0 < t) (hk : ∀ x, 0 ≤ k x) (hg : Growth k t)
    (a b c : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    factor k t a b c (log 3 / (2*t)) * test t u ≤ fibre k a b c u := by
  refine le_trans ?_ (fibre_bound hk hg a b c hu)
  have hm := factor_antitone hk hg a b c
  rcases le_total u (log 3 / (2*t)) with h | h
  · exact mul_le_mul_of_nonneg_right (hm h) ((crossing ht u).1.mpr h)
  · exact mul_le_mul_of_nonpos_right (hm h) ((crossing ht u).2.mpr h)

theorem test_integral (hi : ∀ r, Integrable (fun u => exp (r*u)) μ) (r : ℝ) :
    (∫ u, test r u ∂μ) = 3 * moment μ r - moment μ (3*r) := by
  unfold test moment
  rw [integral_sub ((hi r).const_mul _) (hi _), integral_const_mul]

theorem nonnegative (ht : 0 < t) (hk : ∀ x, 0 ≤ k x) (hg : Growth k t)
    (hu : ∀ᵐ u ∂μ, 0 ≤ u) (hi : ∀ r, Integrable (fun u => exp (r*u)) μ)
    (hs : moment μ (3*t) ≤ 3 * moment μ t) (ν : Measure ℝ) (a b c : ℝ) :
    0 ≤ density ν μ k a b c := by
  refine div_nonneg (integral_nonneg fun z => ?_) (by norm_num)
  by_cases hf : Integrable (fibre k (a-z) (b-z) (c-z)) μ
  · have ih : Integrable (test t) μ := ((hi t).const_mul _).sub (hi _)
    have h := integral_mono_ae (ih.const_mul (factor k t (a-z) (b-z) (c-z)
      (log 3 / (2*t)))) hf (hu.mono fun _ hu' => comparison ht hk hg _ _ _ hu')
    rw [integral_const_mul, test_integral hi] at h
    refine le_trans (mul_nonneg ?_ (sub_nonneg.mpr hs)) h
    unfold factor adjusted
    exact mul_nonneg (mul_nonneg (div_nonneg (hk _) (exp_pos _).le)
      (div_nonneg (hk _) (exp_pos _).le)) (div_nonneg (hk _) (exp_pos _).le)
  · rw [integral_undef hf]
    exact le_rfl


def gap (μ : Measure ℝ) (r : ℝ) := 3 * moment μ r - moment μ (3*r)

theorem continuous_moment (hu : ∀ᵐ u ∂μ, 0 < u)
    (hi : ∀ r, Integrable (fun u => exp (r*u)) μ) : Continuous (moment μ) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  refine continuousAt_of_dominated (F := fun s u : ℝ => exp (s*u))
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) ?_ (hi (r+1))
    (Eventually.of_forall fun u => by fun_prop)
  filter_upwards [gt_mem_nhds (show r < r + 1 by linarith)] with s hs
  filter_upwards [hu] with u hu'
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
  exact mul_le_mul_of_nonneg_right hs.le hu'.le

theorem test_decreasing {r s u : ℝ} (hr : 0 ≤ r) (hs : r < s) (hu : 0 < u) :
    test s u < test r u := by
  have hab : exp (r*u) < exp (s*u) := exp_lt_exp.mpr (by gcongr)
  have ha : 1 ≤ exp (r*u) := one_le_exp (by positivity)
  have hb : 1 < exp (s*u) := ha.trans_lt hab
  have h1 : 1 < exp (s*u)^2 := by nlinarith
  have h2 : 1 ≤ exp (s*u) * exp (r*u) := one_le_mul_of_one_le_of_one_le hb.le ha
  have h3 : 1 ≤ exp (r*u)^2 := by nlinarith
  have hi := mul_pos (sub_pos.mpr hab) (show 0 < exp (s*u)^2 +
    exp (s*u) * exp (r*u) + exp (r*u)^2 - 3 by linarith)
  have cub (x : ℝ) : exp (3*x*u) = exp (x*u)^3 := by
    rw [show 3*x*u = x*u+x*u+x*u by ring, exp_add, exp_add]; ring
  unfold test
  rw [cub, cub]
  linarith only [hi]

theorem gap_decreasing [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, 0 < u)
    (hi : ∀ r, Integrable (fun u => exp (r*u)) μ) :
    StrictAntiOn (gap μ) (Set.Ici 0) := by
  intro r hr s _ hrs
  have hj (t : ℝ) : Integrable (test t) μ := ((hi t).const_mul _).sub (hi _)
  have hl : ∀ᵐ u ∂μ, test s u < test r u :=
    hu.mono fun _ h => test_decreasing hr hrs h
  have hle : test s ≤ᵐ[μ] test r := hl.mono fun _ h => h.le
  unfold gap
  rw [← test_integral hi, ← test_integral hi]
  refine lt_of_le_of_ne (integral_mono_ae (hj s) (hj r) hle) ?_
  intro he
  obtain ⟨_, hlt, heq⟩ := (hl.and ((integral_eq_iff_of_ae_le (hj s) (hj r) hle).mp he)).exists
  exact hlt.ne heq

theorem test_linear {r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) :
    test r u ≤ 3 - r * u := by
  have ha : 1 ≤ exp (r*u) := one_le_exp (by positivity)
  have hi := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (exp (r*u)-1))
  unfold test
  rw [show 3*r*u = r*u+r*u+r*u by ring, exp_add, exp_add]
  linarith only [hi, sq_nonneg (exp (r*u) - 3/2), sq_nonneg (exp (r*u)-1),
    add_one_le_exp (r*u)]

theorem root [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, 0 < u)
    (hi : ∀ r, Integrable (fun u => exp (r*u)) μ) :
    ∃! r, 0 < r ∧ gap μ r = 0 := by
  have hI : Integrable (fun u : ℝ => u) μ := by
    refine (hi 1).mono' (by fun_prop) ?_
    filter_upwards [hu] with u hu'
    rw [Real.norm_eq_abs, abs_of_pos hu', one_mul]
    linarith [add_one_le_exp u]
  have hP : 0 < ∫ u, u ∂μ := by
    have hnn : 0 ≤ᵐ[μ] (fun u : ℝ => u) := hu.mono fun _ h => h.le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h => ?_
    obtain ⟨_, hp, hz⟩ := (hu.and ((integral_eq_zero_iff_of_nonneg_ae hnn hI).mp h.symm)).exists
    exact hp.ne' hz
  let T := 3 / (∫ u, u ∂μ)
  have ht : 0 < T := by unfold T; positivity
  have hb : gap μ T ≤ 0 := by
    have hj : Integrable (test T) μ := ((hi T).const_mul _).sub (hi _)
    have h := integral_mono_ae hj ((integrable_const (3:ℝ)).sub (hI.const_mul T))
      (hu.mono fun _ hp => test_linear ht.le hp)
    simp only [Pi.sub_apply] at h
    rw [test_integral hi, integral_sub (integrable_const _) (hI.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at h
    unfold T at h ⊢
    rw [div_mul_cancel₀ _ hP.ne', sub_self] at h
    exact h
  have hz : 0 < gap μ 0 := by norm_num [gap, moment]
  have hc : Continuous (gap μ) := by
    have := continuous_moment hu hi
    unfold gap
    fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' ht.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (gap μ T) (gap μ 0) from ⟨hb, hz.le⟩)
  have hp : 0 < r := lt_of_le_of_ne hr.1 (fun h => hz.ne' (h.symm ▸ he))
  refine ⟨r, ⟨hp, he⟩, ?_⟩
  intro s hs
  exact (gap_decreasing hu hi).injOn hs.1.le hp.le (hs.2.trans he.symm)


/-- A finite left tail slope expressed by fixed translations. -/
def Tail (k : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ d, Tendsto (fun x => k (x+d) / k x) atBot (𝓝 (exp (t*d)))

def row (k : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) :=
  3 * (k (x+(-p.1-p.2)) / k x) * (k (x+(-p.1+p.2)) / k x)^2 -
    (k (x+(-p.1+p.2)) / k x)^3

theorem row_limit (hd : Tail k t) (z u : ℝ) :
    Tendsto (fun x => row k x (z,u)) atBot (𝓝 (exp (-3*t*z) * test t u)) := by
  have h := (((hd (-z-u)).const_mul 3).mul ((hd (-z+u)).pow 2)).sub ((hd (-z+u)).pow 3)
  have he : 3 * exp (t*(-z-u)) * exp (t*(-z+u))^2 - exp (t*(-z+u))^3 =
      exp (-3*t*z) * test t u := by
    unfold test
    rw [mul_sub (exp _), mul_left_comm (exp _) 3, mul_assoc 3, pow_succ _ 2, pow_two]
    simp only [← exp_add]
    ring_nf
  rw [← he]
  exact h

theorem row_bound (ht : 0 < t) (hk : ∀ x, 0 < k x) (hg : Growth k t)
    (x z u : ℝ) (hu : 0 ≤ u) :
    ‖row k x (z,u)‖ ≤ 4 * (exp (3*t*|z|) * exp (3*t*u)) := by
  let M := exp (t*(|z|+u))
  have hp : 0 < M := exp_pos _
  have bound (d : ℝ) (h : |d| ≤ |z|+u) : k (x+d) / k x ≤ M := by
    rw [div_le_iff₀ (hk _), mul_comm]
    refine (hg _ _).trans (mul_le_mul_of_nonneg_left ?_ (hk _).le)
    unfold M
    rw [add_sub_cancel_left, exp_le_exp]
    exact mul_le_mul_of_nonneg_left h ht.le
  have ha := bound (-z-u) (by simpa [abs_neg, abs_of_nonneg hu] using abs_sub (-z) u)
  have hb := bound (-z+u) (by simpa [abs_neg, abs_of_nonneg hu] using abs_add_le (-z) u)
  have hpos : 0 < k (x+(-z+u)) / k x := div_pos (hk _) (hk _)
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 3))
    (pow_le_pow_left₀ hpos.le hb 2) (sq_nonneg _) (by positivity)
  have h2 := pow_le_pow_left₀ hpos.le hb 3
  have eq : exp (3*t*|z|) * exp (3*t*u) = M^3 := by
    unfold M
    rw [pow_succ, pow_two, ← exp_add, ← exp_add, ← exp_add]
    ring_nf
  rw [eq, Real.norm_eq_abs]
  unfold row
  dsimp
  have hpos' := div_pos (hk (x+(-z-u))) (hk x)
  exact (abs_sub_le _ _ _ |>.trans (by
    rw [sub_zero, zero_sub, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith only [h1, h2]))

/-- The normalized diagonal density has the sign test as its limit,
up to a strictly positive moment of the common centre. -/
theorem diagonal_limit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ht : 0 < t) (hk : ∀ x, 0 < k x) (hc : Continuous k)
    (hg : Growth k t) (hd : Tail k t)
    (hu : ∀ᵐ u ∂μ, 0 < u) (hi : ∀ r, Integrable (fun u => exp (r*u)) μ)
    (hz : Integrable (fun z => exp (3*t*|z|)) ν) :
    Tendsto (fun x => 2 * density ν μ k x x x / (k x)^3)
      atBot (𝓝 (moment ν (-3*t) * gap μ t)) := by
  let B := fun p : ℝ × ℝ => 4 * (exp (3*t*|p.1|) * exp (3*t*p.2))
  have hB : Integrable B (ν.prod μ) := (hz.mul_prod (hi (3*t))).const_mul _
  have hM (x : ℝ) : AEStronglyMeasurable (row k x) (ν.prod μ) := by
    apply Continuous.aestronglyMeasurable
    unfold row
    fun_prop (disch := exact (hk _).ne')
  have hD (x : ℝ) : ∀ᵐ p ∂ν.prod μ, ‖row k x p‖ ≤ B p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hu] with p hp
    exact row_bound ht hk hg x p.1 p.2 hp.le
  have h := tendsto_integral_filter_of_dominated_convergence (l := atBot)
    (F := row k) (f := fun p : ℝ × ℝ => exp (-3*t*p.1) * test t p.2) B
    (Eventually.of_forall hM) (Eventually.of_forall hD) hB
    (Eventually.of_forall fun p => row_limit hd p.1 p.2)
  rw [integral_prod_mul (fun z => exp (-3*t*z)) (test t), test_integral hi] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  rw [integral_prod _ (hB.mono' (hM x) (hD x))]
  unfold density
  dsimp only
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] -- simplify the factor two
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with u
  unfold row fibre
  dsimp
  rw [show x+(-z-u) = x-z-u by ring, show x+(-z+u) = x-z+u by ring]
  ring


/-- The critical point is attained. Necessity only needs testing the
negative diagonal, and sufficiency holds simultaneously on all of ℝ³. -/
theorem exact_threshold [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ht : 0 < t) (hk : ∀ x, 0 < k x) (hc : Continuous k)
    (hg : Growth k t) (hd : Tail k t)
    (hu : ∀ᵐ u ∂μ, 0 < u) (hi : ∀ r, Integrable (fun u => exp (r*u)) μ)
    (hz : Integrable (fun z => exp (3*t*|z|)) ν)
    {r : ℝ} (hr : 0 < r) (he : gap μ r = 0) :
    (∀ a b c, 0 ≤ density ν μ k a b c) ↔ t ≤ r := by
  have hm := gap_decreasing hu hi
  constructor
  · intro h
    have hp : 0 < moment ν (-3*t) := by
      refine integral_exp_pos (hz.mono' (by fun_prop) ?_)
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
      rw [show -3*t*z = 3*t*(-z) by ring]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
    have hl := ge_of_tendsto (diagonal_limit ht hk hc hg hd hu hi hz)
      (Eventually.of_forall fun x => div_nonneg
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h x x x)) (pow_nonneg (hk _).le _))
    by_contra! hn
    have hn' := hm hr.le ht.le hn
    exact (mul_neg_of_pos_of_neg hp (hn'.trans_eq he)).not_ge hl
  · intro h
    apply nonnegative ht (fun x => (hk x).le) hg (hu.mono fun _ hp => hp.le) hi
    exact sub_nonneg.mp (he.symm.trans_le (hm.antitoneOn ht.le hr.le h))

/-- The rate parametrization has scale 1/t. -/
def laplace (t x : ℝ) := t / 2 * exp (-t*|x|)

theorem laplace_growth (ht : 0 < t) : Growth (laplace t) t := by
  intro x y
  unfold laplace
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have hh := abs_sub_le y x 0
  rw [sub_zero, sub_zero, abs_sub_comm y x] at hh
  linarith only [mul_le_mul_of_nonneg_left hh ht.le]

theorem laplace_tail (ht : 0 < t) : Tail (laplace t) t := by
  intro d
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (0:ℝ), eventually_le_atBot (-d)] with x h₁ h₂
  unfold laplace
  rw [abs_of_nonpos (show x+d ≤ 0 by linarith), abs_of_nonpos h₁,
    mul_div_mul_left _ _ (by positivity : t/2 ≠ 0), ← exp_sub]
  ring_nf

theorem laplace_threshold [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ᵐ u ∂μ, 0 < u) (hi : ∀ s, Integrable (fun u => exp (s*u)) μ)
    (hz : Integrable (fun z => exp (3*(1/b)*|z|)) ν)
    {r : ℝ} (hr : 0 < r) (he : gap μ r = 0) :
    (∀ x y z, 0 ≤ density ν μ (laplace (1/b)) x y z) ↔ 1/r ≤ b := by
  have ht : 0 < 1/b := by positivity
  rw [exact_threshold ht (fun x => by unfold laplace; positivity)
    (by unfold laplace; fun_prop) (laplace_growth ht) (laplace_tail ht) hu hi hz hr he,
    div_le_iff₀ hb, div_le_iff₀ hr, mul_comm]

#print axioms nonnegative
#print axioms root
#print axioms diagonal_limit
#print axioms exact_threshold
#print axioms laplace_threshold

/-! ## Event probabilities

Use the product volume measure on three real coordinates. The signed table
has mass one independently of the slope test. -/

abbrev X := (ℝ × ℝ) × ℝ

def joint (k : ℝ → ℝ) (x : X) := k x.1.1 * k x.1.2 * k x.2

def mixed (k : ℝ → ℝ) (x : X) (p : ℝ × ℝ) :=
  fibre k (x.1.1-p.1) (x.1.2-p.1) (x.2-p.1) p.2

def pdf (ν μ : Measure ℝ) (k : ℝ → ℝ) (x : X) :=
  density ν μ k x.1.1 x.1.2 x.2

theorem joint_mass (h : (∫ y, k y) = 1) (s : X) : (∫ x, joint k (x-s)) = 1 := by
  change (∫ x : X, k (x.1.1-s.1.1) * k (x.1.2-s.1.2) * k (x.2-s.2)) = 1
  rw [Measure.volume_eq_prod, integral_prod_mul (fun y : ℝ × ℝ => k (y.1-s.1.1) * k (y.2-s.1.2)) (fun z => k (z-s.2)),
    Measure.volume_eq_prod, integral_prod_mul (fun y => k (y-s.1.1)) (fun y => k (y-s.1.2))]
  simp_rw [integral_sub_right_eq_self k, h, one_mul]


theorem mixed_integrable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : Continuous k) (hk : ∀ x, 0 ≤ k x) (h : (∫ y, k y) = 1) :
    Integrable (Function.uncurry (mixed k)) (volume.prod (ν.prod μ)) ∧
    ∀ p, (∫ x, mixed k x p) = 2 := by
  let A := fun p : ℝ × ℝ => ((p.1+p.2,p.1-p.2), p.1-p.2)
  let B := fun p : ℝ × ℝ => ((p.1-p.2,p.1+p.2), p.1-p.2)
  let C := fun p : ℝ × ℝ => ((p.1-p.2,p.1-p.2), p.1+p.2)
  let D := fun p : ℝ × ℝ => ((p.1-p.2,p.1-p.2), p.1-p.2)
  have eq (x : X) (p : ℝ × ℝ) : mixed k x p =
      joint k (x-A p) + joint k (x-B p) + joint k (x-C p) - joint k (x-D p) := by
    simp [joint, A, B, C, D, mixed, fibre, sub_add_eq_sub_sub, sub_sub_eq_add_sub]
    ring_nf
  have hi (s : X) : Integrable (fun x => joint k (x-s)) :=
    integrable_of_integral_eq_one (joint_mass h s)
  have hj (s : ℝ × ℝ → X) (hs : Continuous s) :
      Integrable (fun q : X × ℝ × ℝ => joint k (q.1 - s q.2)) (volume.prod (ν.prod μ)) := by
    refine (integrable_prod_iff' (Continuous.aestronglyMeasurable (by unfold joint; fun_prop))).2
      ⟨Eventually.of_forall fun p => hi (s p), ?_⟩
    have hn (y : X) : ‖joint k y‖ = joint k y :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg (mul_nonneg (mul_nonneg (hk _) (hk _)) (hk _)))
    simp_rw [hn, joint_mass h]
    exact integrable_const _
  constructor
  · change Integrable (fun q : X × ℝ × ℝ => mixed k q.1 q.2) _
    simp_rw [eq]
    exact (((hj A (by unfold A; fun_prop)).add (hj B (by unfold B; fun_prop))).add
      (hj C (by unfold C; fun_prop))).sub (hj D (by unfold D; fun_prop))
  · intro p
    simp_rw [eq]
    have hAB : Integrable (fun x => joint k (x-A p) + joint k (x-B p)) :=
      (hi (A p)).add (hi (B p))
    have hABC : Integrable (fun x => joint k (x-A p) + joint k (x-B p) + joint k (x-C p)) :=
      hAB.add (hi (C p))
    rw [integral_sub hABC (hi (D p)), integral_add hAB (hi (C p)),
      integral_add (hi (A p)) (hi (B p))]
    norm_num [joint_mass h]

theorem pdf_mass [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : Continuous k) (hk : ∀ x, 0 ≤ k x) (h : (∫ y, k y) = 1) :
    (∫ x, pdf ν μ k x) = 1 := by
  obtain ⟨hi, hm⟩ := mixed_integrable (μ := μ) (ν := ν) hc hk h
  have he : (fun x => pdf ν μ k x) =ᵐ[volume]
      (fun x => (∫ p, mixed k x p ∂ν.prod μ) / 2) := by
    filter_upwards [hi.prod_right_ae] with x hx
    rw [integral_prod (mixed k x) hx]
    rfl
  rw [integral_congr_ae he, integral_div, integral_integral_swap hi]
  simp_rw [hm]
  norm_num

#print axioms pdf_mass

theorem continuous_pdf [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : Continuous k) (hk : ∀ x, 0 ≤ k x) {C : ℝ} (hb : ∀ x, k x ≤ C) :
    Continuous (pdf ν μ k) := by
  have hC := (hk 0).trans (hb 0)
  have h3 (x y z : ℝ) : ‖k x * k y * k z‖ ≤ C^3 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hk _) (hk _)) (hk _)),
      pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul (hb _) (hb _) (hk _) hC) (hb _) (hk _) (by positivity)
  have hB (x : X) : ∀ᵐ p ∂ν.prod μ, ‖mixed k x p‖ ≤ 4*C^3 := by
    filter_upwards with p
    unfold mixed fibre
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (h3 _ _ _) (h3 _ _ _))) (h3 _ _ _))) (h3 _ _ _)).trans ?_
    exact le_of_eq (by ring)
  have hM (x : X) : AEStronglyMeasurable (mixed k x) (ν.prod μ) := by
    apply Continuous.aestronglyMeasurable
    unfold mixed fibre
    fun_prop
  have eq : pdf ν μ k = fun x => (∫ p, mixed k x p ∂ν.prod μ) / 2 := by
    funext x
    rw [integral_prod _ ((integrable_const _).mono' (hM x) (hB x))]
    rfl
  rw [eq]
  refine (continuous_of_dominated hM hB (integrable_const _) ?_).div_const _
  filter_upwards with p
  unfold mixed fibre
  fun_prop

/-- Agreement with the smoothed signed table on every measurable event. -/
def Law (ν μ : Measure ℝ) (k : ℝ → ℝ) : Prop :=
  ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧ ∀ S, MeasurableSet S →
    ρ.real S = ∫ x in S, pdf ν μ k x

theorem law_iff [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : Continuous k) (hk : ∀ x, 0 ≤ k x) {C : ℝ} (hb : ∀ x, k x ≤ C)
    (h : (∫ y, k y) = 1) :
    Law ν μ k ↔ ∀ x y z, 0 ≤ density ν μ k x y z := by
  have hm := pdf_mass (μ := μ) (ν := ν) hc hk h
  have hf := integrable_of_integral_eq_one hm
  constructor
  · rintro ⟨ρ, _, hρ⟩ x y z
    let f := pdf ν μ k
    have hfc : Continuous f := continuous_pdf hc hk hb
    let S := {q | f q < 0}
    have hS : MeasurableSet S := (isOpen_lt hfc continuous_const).measurableSet
    have he : (fun q => min (f q) 0) = S.indicator f := by
      funext q
      by_cases hq : f q < 0
      · rw [min_eq_left hq.le, Set.indicator_of_mem (show q ∈ S from hq)]
      · rw [min_eq_right (le_of_not_gt hq), Set.indicator_of_notMem (show q ∉ S from hq)]
    have ha : (∫ q, min (f q) 0) = 0 := by
      apply le_antisymm (integral_nonpos fun q => min_le_right _ _)
      change 0 ≤ ∫ q, min (f q) 0
      rw [he, integral_indicator hS]
      change 0 ≤ ∫ q in S, pdf ν μ k q
      rw [← hρ S hS]
      exact measureReal_nonneg
    have hi : Integrable (fun q => min (f q) 0) := he.symm ▸ hf.indicator hS
    have hz : (fun q => min (f q) 0) =ᵐ[volume] 0 :=
      (integral_eq_iff_of_ae_le hi (integrable_zero _ _ _) (Eventually.of_forall fun q =>
        min_le_right _ _)).mp (by simpa using ha)
    have h₀ := (hfc.min continuous_const).ae_eq_iff_eq volume continuous_const |>.mp hz
    exact min_eq_right_iff.mp (congrFun h₀ ((x,y),z))
  · intro hp
    have hn : 0 ≤ᵐ[volume] pdf ν μ k := Eventually.of_forall fun x => hp _ _ _
    let ρ := (volume : Measure X).withDensity (fun x => ENNReal.ofReal (pdf ν μ k x))
    have hρ (S : Set X) (hS : MeasurableSet S) :
        ρ S = ENNReal.ofReal (∫ x in S, pdf ν μ k x) := by
      unfold ρ
      rw [withDensity_apply _ hS, ofReal_integral_eq_lintegral_ofReal hf.integrableOn
        (ae_restrict_of_ae hn)]
    refine ⟨ρ, ⟨?_⟩, fun S hS => ?_⟩
    · rw [hρ _ MeasurableSet.univ, setIntegral_univ, hm, ENNReal.ofReal_one]
    · rw [Measure.real, hρ _ hS, ENNReal.toReal_ofReal
        (integral_nonneg_of_ae (ae_restrict_of_ae hn))]

#print axioms law_iff

/-- Full probability-law criterion for a bounded normalized kernel with
a finite positive translation slope. -/
theorem law_threshold [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ht : 0 < t) (hk : ∀ x, 0 < k x) (hc : Continuous k)
    {C : ℝ} (hb : ∀ x, k x ≤ C) (h : (∫ y, k y) = 1)
    (hg : Growth k t) (hd : Tail k t)
    (hu : ∀ᵐ u ∂μ, 0 < u) (hi : ∀ s, Integrable (fun u => exp (s*u)) μ)
    (hz : Integrable (fun z => exp (3*t*|z|)) ν)
    {r : ℝ} (hr : 0 < r) (he : gap μ r = 0) :
    Law ν μ k ↔ t ≤ r :=
  (law_iff hc (fun x => (hk x).le) hb h).trans
    (exact_threshold ht hk hc hg hd hu hi hz hr he)

#print axioms law_threshold

/-! ## The nearest zero of the three-line transform

The positive scalar prefactor is omitted. A tangent-line bound on each
exponential proves the required three-term Jensen inequality. -/

def bracket (μ : Measure ℝ) (x y z : ℝ) :=
  let s := -(x+y+z)
  moment μ (2*x+s) + moment μ (2*y+s) + moment μ (2*z+s) - moment μ s

theorem tangent (x y : ℝ) : exp x * (y-x+1) ≤ exp y := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rwa [← exp_add, add_sub_cancel] at h

theorem jensen (hi : ∀ s, Integrable (fun u => exp (s*u)) μ) (x y z : ℝ) :
    gap μ (-(x+y+z)/3) ≤ bracket μ x y z := by
  let s := -(x+y+z)
  have h : 3 * moment μ (s/3) ≤ moment μ (2*x+s) + moment μ (2*y+s) +
      moment μ (2*z+s) := by
    have ha := hi (2*x+s)
    have hb := hi (2*y+s)
    have hc := hi (2*z+s)
    have hd : Integrable (fun u => exp ((2*x+s)*u) + exp ((2*y+s)*u)) μ := ha.add hb
    unfold moment
    rw [← integral_const_mul, ← integral_add ha hb, ← integral_add hd hc]
    apply integral_mono ((hi _).const_mul _) (hd.add hc)
    intro u
    have h₁ := tangent (s/3*u) ((2*x+s)*u)
    have h₂ := tangent (s/3*u) ((2*y+s)*u)
    have h₃ := tangent (s/3*u) ((2*z+s)*u)
    change 3 * exp (s/3*u) ≤ exp ((2*x+s)*u) + exp ((2*y+s)*u) + exp ((2*z+s)*u)
    unfold s at *
    linarith only [h₁, h₂, h₃]
  unfold gap
  rw [show 3 * (-(x+y+z)/3) = s by unfold s; ring]
  exact sub_le_sub h (le_refl _)

theorem nearest_zero [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, 0 < u) (hi : ∀ s, Integrable (fun u => exp (s*u)) μ)
    {r : ℝ} (hr : 0 < r) (he : gap μ r = 0) :
    bracket μ (-r) (-r) (-r) = 0 ∧
    ∀ x y z, bracket μ x y z ≤ 0 → x^2+y^2+z^2 ≤ 3*r^2 → x = -r ∧ y = -r ∧ z = -r := by
  constructor
  · unfold bracket
    dsimp only
    rw [show 2*(-r) + -(-r + -r + -r) = r by ring,
      show -(-r + -r + -r) = 3*r by ring]
    unfold gap at he
    linarith
  intro x y z hb hn
  let s := -(x+y+z)/3
  have hs : gap μ s ≤ 0 := (jensen hi x y z).trans hb
  have hsr : r ≤ s := by
    by_contra! h
    rcases le_total 0 s with hp | hp
    · exact (gap_decreasing hu hi hp hr.le h).not_ge (hs.trans_eq he.symm)
    · have ht : moment μ (3*s) ≤ moment μ s := by
        refine integral_mono_ae (hi _) (hi _) ?_
        filter_upwards [hu] with u hu'
        rw [exp_le_exp]
        exact mul_le_mul_of_nonneg_right (by linarith) hu'.le
      have hi' : 0 < moment μ s := integral_exp_pos (hi s)
      unfold gap at hs
      linarith
  have hh : 0 ≤ r * (s-r) := mul_nonneg hr.le (sub_nonneg.mpr hsr)
  unfold s at hh
  have h₁ := sq_nonneg (x+r)
  have h₂ := sq_nonneg (y+r)
  have h₃ := sq_nonneg (z+r)
  have hx : (x+r)^2 = 0 := by linarith only [h₁, h₂, h₃, hn, hh]
  have hy : (y+r)^2 = 0 := by linarith only [h₁, h₂, h₃, hn, hh]
  have hz : (z+r)^2 = 0 := by linarith only [h₁, h₂, h₃, hn, hh]
  exact ⟨eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hx),
    eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hy),
    eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hz)⟩

#print axioms nearest_zero
end GaussianNoise.Sharp
