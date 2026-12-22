import TetraStereo.Gaussian.RealDegree

/-!
# Graviterra — converse and inversion of a real degree profile

Every supported subprobability gives an admissible profile. An atom is
a jump of the observable right derivative. The vanishing test at x
detects the absence of mass strictly below x, even at an atom.
-/

noncomputable section
namespace Graviterra.RealDegree

open Set Function MeasureTheory Filter

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem hinge_convex (x y a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = 1) :
    hinge (a*x+b*y) d ≤ a*hinge x d + b*hinge y d := by
  apply max_le
  · have w : a*x+b*y-d = a*(x-d)+b*(y-d) := by
      linarith only [congrArg (fun t : ℝ => t*d) e]
    rw [w]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

theorem Represents.profile (h : Represents μ f) : Profile f := by
  letI := h.finite
  have e : f = transform μ := funext h.formula
  rw [e]
  have i := integrable h.support
  constructor
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul,transform]
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add ((i x).const_mul a) ((i y).const_mul b)]
    exact integral_mono (i _) (((i x).const_mul a).add ((i y).const_mul b))
      fun d => hinge_convex x y a b d ha hb hab
  · intro x y hxy
    exact integral_mono (i x) (i y) fun d => sub_nonneg.mp (difference hxy d).1
  · intro x y hxy
    unfold transform
    rw [← integral_sub (i y) (i x)]
    refine (integral_mono ((i y).sub (i x)) (integrable_const (y-x))
      (fun d => (difference hxy d).2)).trans ?_
    rw [integral_const,smul_eq_mul]
    have m : μ.real univ ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h.total
    exact mul_le_of_le_one_left (sub_nonneg.mpr hxy) m
  exact fun _ hx => zero h.support hx

theorem classification : Profile f ↔ ∃! μ : Measure ℝ, Represents μ f :=
  ⟨Profile.representation,fun ⟨_,h,_⟩ => h.profile⟩

theorem Represents.interval (h : Represents μ f) {a b : ℝ} (le : a ≤ b) :
    μ.real (Ioc a b) = right f b - right f a := by
  have p := h.profile
  rw [h.unique p.represents,measureReal_def,p.cdf.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (p.cdf.mono le)),p.cdf_eq,p.cdf_eq]

theorem Represents.atom (h : Represents μ f) (x : ℝ) :
    μ.real {x} = right f x - leftLim (right f) x := by
  have p := h.profile
  have e : (p.cdf : ℝ → ℝ) = right f := funext p.cdf_eq
  rw [h.unique p.represents,measureReal_def,p.cdf.measure_singleton,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (p.cdf.mono.leftLim_le le_rfl)),e]

theorem Represents.zero_iff (h : Represents μ f) (x : ℝ) :
    f x = 0 ↔ μ (Iio x) = 0 := by
  letI := h.finite
  have eq : f x = ∫ d, hinge x d ∂μ := h.formula x
  have pos : 0 ≤ᵐ[μ] hinge x := Eventually.of_forall fun _ => le_max_right _ _
  rw [eq,integral_eq_zero_iff_of_nonneg_ae pos (integrable h.support x)]
  change (∀ᵐ d ∂μ, hinge x d = 0) ↔ μ (Iio x) = 0
  have a (d : ℝ) : hinge x d = 0 ↔ x ≤ d :=
    ⟨fun z => sub_nonpos.mp ((le_max_left (x-d) 0).trans_eq z),
      fun hd => max_eq_right (sub_nonpos.mpr hd)⟩
  simp_rw [a]
  rw [ae_iff]
  simp only [not_le]
  rfl

#print axioms Represents.profile
#print axioms classification
#print axioms Represents.interval
#print axioms Represents.atom
#print axioms Represents.zero_iff

end Graviterra.RealDegree
end
