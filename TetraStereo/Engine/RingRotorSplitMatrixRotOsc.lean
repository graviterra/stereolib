import TetraStereo.Engine.RingRotorSplitMatrixRotDisk

/-! # Projected oscillations and their unattainable positive endpoints -/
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


def differences (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ) (n : ℕ) : Set ℝ :=
  {t | ∃ r x y, x ∈ D.box n r ∧ y ∈ D.box n r ∧ t = line H L n x - line H L n y}

def osc (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ) (n : ℕ) :=
  sSup (D.differences H L n)

lemma zero_mem (n : ℕ) : 0 ∈ D.differences H L n := by
  obtain ⟨r,hr⟩ := D.center n
  exact ⟨r,r,r,hr,hr,(sub_self _).symm⟩

lemma abs_mem {n : ℕ} {t : ℝ} (ht : t ∈ D.differences H L n) :
    |t| ∈ D.differences H L n := by
  rcases abs_choice t with h|h
  · rwa [h]
  obtain ⟨r,x,y,hx,hy,he⟩ := ht
  exact ⟨r,y,x,hy,hx,by rw [h,he,neg_sub]⟩

variable {C : ℝ} (F : Regular S C)
include F

lemma diff_bound (n : ℕ) :
    4*C*(D.radius n*‖H.inverseRow L (n+1)‖) ∈ upperBounds (D.differences H L n) := by
  rintro _ ⟨r,x,y,hx,hy,rfl⟩
  have hj : ‖x-y‖ ≤ 4*D.radius n := by
    have h := norm_sub_le_norm_sub_add_norm_sub x r y
    rw [norm_sub_rev r y] at h
    linarith [D.bounded hx,D.bounded hy]
  exact (le_abs_self _).trans ((line_bound (H:=H) (L:=L) F n x y).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj F.pos.le)
      (norm_nonneg _)).trans_eq (by ring)))

lemma osc_max {n : ℕ} {t : ℝ} (h : t ∈ D.differences H L n) :
    |t| ≤ D.osc H L n := le_csSup ⟨_,D.diff_bound F n⟩ (D.abs_mem h)

lemma osc_nonneg (n : ℕ) : 0 ≤ D.osc H L n :=
  le_csSup ⟨_,D.diff_bound F n⟩ (D.zero_mem n)

omit F in
include J F in
theorem strict {n : ℕ} {t : ℝ} (h : t ∈ D.differences H L n) (ht : t ≠ 0) :
    |t| < D.osc H L n := by
  obtain ⟨r,x,y,hx,hy,he⟩ := D.abs_mem h
  have hp : 0 < D.radius n := by
    rcases (D.nonneg n).eq_or_lt with hz|hz
    · rw [D.zero_box _ _ hz.symm] at hx hy
      rw [show x = r from hx,show y = r from hy,sub_self,abs_eq_zero] at he
      contradiction
    exact hz
  have hv := H.nonzero (n+1) J.ne
  have hc := F.pos
  let d := D.radius n - ‖x.ofLp-r.ofLp‖
  have hd : 0 < d := D.margin hx hp
  let t' := d/(2*C*‖S.P (n+1) a‖)
  have ht' : 0 < t' := by unfold t'; positivity
  have hi : C * (|t'| * ‖S.P (n+1) a‖) < d := by
    rw [abs_of_pos ht']
    unfold t'
    field_simp
    linarith
  obtain ⟨u,hu,he'⟩ := displace J D F hx hi
  have hm : |t|+t' ∈ D.differences H L n := ⟨r,u,y,hu,hy,by rw [he',he]; ring⟩
  exact (lt_add_of_pos_right _ ht').trans_le
    ((le_abs_self _).trans (D.osc_max F hm))

assert_kernel_only diff_bound
assert_kernel_only strict
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
