import TetraStereo.Engine.RingRotorSplitMatrixRotWidth

/-! # Why a nonzero launch difference at the radius still separates -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)


def Inside (D : Panel) (q r : Record (Fin 2)) := ∀ n, q n ∈ D.box n (r n)
def Interior (D : Panel) (S : Model (Fin 2)) (μ : Measure (Bath (Fin 2))) (x : Phase (Fin 2)) :=
  ∀ᵐ w ∂bath μ, D.Inside (S.positions x w.1) (D.output S x w)

lemma Inside.weighted {D : Panel} {q r : Record (Fin 2)} (h : D.Inside q r)
    (hs : Summable (D.width p)) :
    Summable (fun j : ℕ => ‖r j - q j‖ * ((j+1:ℕ):ℝ)^(p/2)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) (hs.mul_left 2)
  rw [width,← mul_assoc,norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (D.bounded (h j)) (by positivity)

variable {C : ℝ} (F : Regular S C)
include J F

lemma strict_sum (hs : Summable (D.osc H L)) {t : ℕ → ℝ}
    (ht : ∀ j, t j ∈ D.differences H L j) (hts : Summable t) (he : (∑' j, t j) ≠ 0) :
    |∑' j, t j| < D.radiusStar H L := by
  obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra! h
    simp [h] at he
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hts.norm).trans_lt
    (Summable.tsum_lt_tsum (fun n => (Real.norm_eq_abs _).le.trans (D.osc_max F (ht n)))
      ((Real.norm_eq_abs _).trans_lt (strict J D F (ht i) hi)) hts.norm hs)

theorem outside [IsProbabilityMeasure μ] (hc : Corrected μ H L p)
    (hs : Summable (D.osc H L)) (hw : Summable (D.width p))
    (x y : Phase (Fin 2)) (hx : D.Interior S μ x) (hy : D.Interior S μ y)
    (hne : L (S.u x) ≠ L (S.u y))
    (hd : D.radiusStar H L ≤ |L (S.u x) - L (S.u y)|) :
    D.law S μ x ⟂ₘ D.law S μ y := by
  obtain ⟨T,_,he⟩ := hc
  have hg : ∀ᵐ w ∂bath μ, ∀ x r, D.Inside (S.positions x w.1) r →
      let v := fun j => H.inverseRow L (j+1) (S.cell j (S.positions x w.1 j) - S.cell j (r j))
      Summable v ∧ T r = L (S.u x) + ∑' j, v j := by
    unfold bath
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with w h x r hr
    exact h x r (hr.weighted hw)
  refine Split.Storage.separate (D.output_meas x) (D.output_meas y)
    (hg.and hx) (hg.and hy) ?_
  rintro w v ⟨hw',hw''⟩ ⟨hv',hv''⟩ he'
  rw [he'] at hw''
  obtain ⟨ha,hta⟩ := hw' x _ hw''
  obtain ⟨hb,htb⟩ := hv' y _ hv''
  let d := fun j => line H L j (S.positions y v.1 j) - line H L j (S.positions x w.1 j)
  have hd' : ∀ j, d j ∈ D.differences H L j :=
    fun j => ⟨_,_,_,hv'' j,hw'' j,rfl⟩
  have heq := (hb.hasSum.sub ha.hasSum)
  have hz : HasSum d (L (S.u x) - L (S.u y)) := by
    convert heq using 1
    · funext j
      simp [d,line]
    · linarith
  apply hd.not_gt
  have hn := (sub_ne_zero.mpr hne)
  rw [← hz.tsum_eq] at hn ⊢
  exact strict_sum J D F hs hd' hz.summable hn

assert_kernel_only strict_sum
assert_kernel_only outside
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
