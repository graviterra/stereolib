import TetraStereo.Engine.RingRotorSplitMatrixRotMatch

/-! # A common report defeats singularity for every attainable finite projected gap -/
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

open GaussianBound
open Split.Storage (Class white_volume)
open Split.Storage.Device (putRow put_meas)


variable {C : ℝ} (F : Regular S C) {κ : ℝ} {s : ℕ → ℝ}
    [IsProbabilityMeasure μ] (hμ : Admits μ κ s) (G : Gate μ H L p b)
include F hμ G

theorem contact {m : ℕ} (x y : Phase (Fin 2))
    (hd : D.Reach H L m (L (S.u y) - L (S.u x))) :
    ¬ D.law S μ x ⟂ₘ D.law S μ y := by
  rintro ⟨A,hA,hx,hy⟩
  have hx' : ∀ᵐ v ∂D.law S μ x, v ∈ Aᶜ := by simpa [ae_iff] using hx
  have hy' : ∀ᵐ v ∂D.law S μ y, v ∈ A := by simpa [ae_iff] using hy
  obtain ⟨q,v,hq,hv,he,ht⟩ := D.prefix_match F m x y hd _ _
    ((D.law_ae hμ x m hA.compl).mp hx') ((D.law_ae hμ y m hA).mp hy')
  have hs := G.restart m _ _ (.inl he)
  obtain ⟨r,hr,hr'⟩ := (hq.and (hv.filter_mono hs.ae_le)).exists
  let U := fun j => (stitch m q r j).ofLp
  let V := fun j => (stitch m v r j).ofLp
  have hh (j) (hj : j < m) :
      U j = V j ∨ ∃ a, U j ∈ D.cell j a ∧ V j ∈ D.cell j a := by
    simpa only [U,V,stitch,if_pos hj] using ht j hj
  have he' (j) (hj : m ≤ j) : U j = V j := by simp [U,V,stitch,not_lt.mpr hj]
  obtain ⟨a,b,ha,hb,hab⟩ := D.matching_errors m hh he' _ _ hr hr'
  have hr' : D.report (stitch m q r,a) = D.report (stitch m v r,b) :=
    funext fun j => congrArg (WithLp.toLp 2) (congrFun hab j)
  exact ha (hr'.symm ▸ hb)

assert_kernel_only contact
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
