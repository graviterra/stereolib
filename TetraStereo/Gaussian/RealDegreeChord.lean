import TetraStereo.Gaussian.RealDegreeClassification

/-!
# Graviterra — exactly when interpolation loses information

A single strict interior sample agrees with the chord joining the two
endpoints precisely when the real degree law gives no mass to the open
interval. Atoms at the endpoints are allowed. This applies in particular
to each cell between successive integer column lengths.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set Filter MeasureTheory

def gap (a b t d : ℝ) :=
  (1-t) * hinge a d + t * hinge b d - hinge ((1-t)*a + t*b) d

variable {a b t : ℝ} (ab : a ≤ b) (lo : 0 < t) (hi : t < 1)
include lo hi

theorem gap_nonneg (a b d : ℝ) : 0 ≤ gap a b t d :=
  sub_nonneg.mpr (hinge_convex a b (1-t) t d (sub_nonneg.mpr hi.le) lo.le
    (sub_add_cancel _ _))

include ab

theorem gap_zero (d : ℝ) : gap a b t d = 0 ↔ d ∉ Ioo a b := by
  rcases le_or_gt d a with da|da
  · have x : d ≤ (1-t)*a + t*b := by
      linarith only [da,mul_nonneg lo.le (sub_nonneg.mpr ab)]
    refine iff_of_true ?_ (fun h => da.not_gt h.1)
    simp only [gap,hinge,max_eq_left (sub_nonneg.mpr da),
      max_eq_left (sub_nonneg.mpr (da.trans ab)),max_eq_left (sub_nonneg.mpr x)]
    ring
  rcases le_or_gt b d with bd|bd
  · have x : (1-t)*a + t*b ≤ d := by
      linarith only [bd,mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr ab)]
    refine iff_of_true ?_ (fun h => bd.not_gt h.2)
    simp only [gap,hinge,max_eq_right (sub_nonpos.mpr (ab.trans bd)),
      max_eq_right (sub_nonpos.mpr bd),max_eq_right (sub_nonpos.mpr x),mul_zero,add_zero,sub_zero]
  refine iff_of_false (ne_of_gt ?_) (fun h => h ⟨da,bd⟩)
  unfold gap hinge
  rw [max_eq_right (sub_nonpos.mpr da.le),max_eq_left (sub_nonneg.mpr bd.le),mul_zero,zero_add]
  apply sub_pos.mpr
  exact max_lt (by linarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr da)])
    (mul_pos lo (sub_pos.mpr bd))

theorem Represents.chord {μ : Measure ℝ} {f : ℝ → ℝ} (h : Represents μ f) :
    f ((1-t)*a + t*b) = (1-t)*f a + t*f b ↔ μ (Ioo a b) = 0 := by
  letI := h.finite
  have i := integrable h.support
  have j : Integrable (fun d => (1-t)*hinge a d + t*hinge b d) μ :=
    ((i a).const_mul (1-t)).add ((i b).const_mul t)
  have k := i ((1-t)*a+t*b)
  have m : Integrable (gap a b t) μ := j.sub k
  have e : (∫ d, gap a b t d ∂μ) = (1-t)*f a + t*f b - f ((1-t)*a+t*b) := by
    unfold gap
    rw [integral_sub j k,integral_add ((i a).const_mul (1-t)) ((i b).const_mul t),
      integral_const_mul,integral_const_mul]
    simp only [h.formula,hinge]
  have p : 0 ≤ᵐ[μ] gap a b t := Eventually.of_forall (gap_nonneg lo hi a b)
  rw [eq_comm,← sub_eq_zero,← e,integral_eq_zero_iff_of_nonneg_ae p m]
  change (∀ᵐ d ∂μ, gap a b t d = 0) ↔ _
  simp_rw [gap_zero ab lo hi]
  rw [ae_iff]
  simp
  rfl

#print axioms gap_nonneg
#print axioms gap_zero
#print axioms Represents.chord

end Graviterra.RealDegree
end
