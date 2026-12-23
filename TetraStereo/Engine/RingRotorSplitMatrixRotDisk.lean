import TetraStereo.Engine.RingRotorSplitMatrixRotBox

/-! # An explicit controlled displacement of the projected level inside a cell -/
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


structure Regular (S : Model (Fin 2)) (C : ℝ) : Prop where
  pos : 0 < C
  upper : ∀ n x y, ‖S.cell n x - S.cell n y‖ ≤ C * ‖x-y‖
  lower : ∀ n x y, ‖x-y‖ ≤ C * ‖S.cell n x - S.cell n y‖
  onto : ∀ n, Function.Surjective (S.cell n)

def line (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ) (n : ℕ) (x : Plane) :=
  H.inverseRow L (n+1) (S.cell n x)

variable {C : ℝ} (F : Regular S C)

include F in
lemma line_bound (n : ℕ) (x y : Plane) :
    |line H L n x - line H L n y| ≤ ‖H.inverseRow L (n+1)‖ * (C * ‖x-y‖) := by
  rw [line,line,← map_sub,← Real.norm_eq_abs]
  exact ((H.inverseRow _ _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (F.upper n x y) (norm_nonneg _))

def liftAt (S : Model (Fin 2)) (a : Plane) (n : ℕ) (t : ℝ) := ((-1:ℝ)^(n+1)*t) • S.P (n+1) a

include J in
lemma liftAt_proj (n : ℕ) (t : ℝ) :
    H.inverseRow L (n+1) (liftAt S a n t) = t := by
  simpa only [level,sectionAt,u_source,liftAt] using J.level_section (n+1) t

lemma liftAt_norm (S : Model (Fin 2)) (a : Plane) (n : ℕ) (t : ℝ) :
    ‖liftAt S a n t‖ = |t| * ‖S.P (n+1) a‖ := by simp [liftAt,norm_smul]

include J F in
theorem displace {n : ℕ} {r q : Plane} (h : q ∈ D.box n r) {t : ℝ}
    (ht : C * (|t| * ‖S.P (n+1) a‖) < D.radius n - ‖q.ofLp-r.ofLp‖) :
    ∃ y ∈ D.box n r, line H L n y = line H L n q + t := by
  obtain ⟨y,hy⟩ := F.onto n (S.cell n q + liftAt S a n t)
  refine ⟨y,D.inner h ((F.lower n y q).trans_lt ?_),?_⟩
  · rwa [hy,add_sub_cancel_left,liftAt_norm]
  · rw [line,line,hy,map_add,liftAt_proj J]

assert_kernel_only line_bound
assert_kernel_only displace
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
