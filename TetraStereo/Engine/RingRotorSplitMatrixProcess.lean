import TetraStereo.Engine.RingRotorSplitMatrixDistribution

/-! # The square-root loss of translating either summand controls the reported loss -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp


def Pays (p : ℝ → ℝ) (t K : ℝ) :=
  ∃ c : ℝ → ℝ, Integrable c ∧ (∫ x, c x) = K ∧ ∀ᵐ x : ℝ, Loss (p x) (p (x+t)) (c x)

namespace Pays
variable {p q f g : ℝ → ℝ} {s t K M : ℝ}

theorem add (hp : Pays p t K) (hq : Pays q t M) {r : ℝ → ℝ}
    (hr : ∀ᵐ x : ℝ, p x + q x = r x) : Pays r t (K+M) := by
  obtain ⟨a,ha,ha',he⟩ := hp
  obtain ⟨b,hb,hb',hf⟩ := hq
  refine ⟨fun x => a x + b x,ha.add hb,by rw [integral_add ha hb,ha',hb'],?_⟩
  have hh : ∀ᵐ x : ℝ, p (x+t) + q (x+t) = r (x+t) :=
    (measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae hr
  filter_upwards [he,hf,hr,hh] with x H G U V
  rw [← U,← V]
  exact H.add G

theorem bound (hp : Pays p t K) (hp' : Piece p) :
    Integrable (gap (fun x => √(p x)) t) ∧ (∫ x, gap (fun y => √(p y)) t x) ≤ K := by
  obtain ⟨c,hc,hc',he⟩ := hp
  have hu : gap (fun x => √(p x)) t ≤ᵐ[volume] c := by
    filter_upwards [he] with x hx
    exact hx.bound (hp'.pos _) (hp'.pos _)
  have hi := hc.mono' (gap_meas hp'.meas.sqrt t).aestronglyMeasurable
    (show ∀ᵐ x : ℝ, ‖gap (fun x => √(p x)) t x‖ ≤ c x from by
      filter_upwards [hu] with x hx
      rwa [Real.norm_of_nonneg (show 0 ≤ gap (fun x => √(p x)) t x from sq_nonneg _)])
  exact ⟨hi,(integral_mono_ae hi hc hu).trans_eq hc'⟩

theorem left (s : ℝ) (hf : Piece f) (hg : Piece g)
    {F : ℝ → ℝ} (hF : ∀ z, (F z)^2 = f z) (hc : Piece (gap F t)) :
    Pays (blend s f g) t ((∫ x, gap F t x) * ∫ z, g z) := by
  refine ⟨_,(hc.pool hg s).int,hc.total hg s,?_⟩
  filter_upwards [hf.slices hg s,(hf.shift t).slices hg s,hc.slices hg s] with x h₁ h₂ h₃
  have hh (z : ℝ) : x+t-s*z = x-s*z+t := by ring
  simp only [blend,hh]
  apply Loss.mix h₁ h₂ h₃
  intro z
  have h := (Loss.exact (F (x-s*z)) (F (x-s*z+t))).mul (hg.pos z)
  rw [hF,hF] at h
  exact h

theorem right (hs : 0 < s) (hf : Piece f) (hg : Piece g)
    {G : ℝ → ℝ} (hG : ∀ z, (G z)^2 = g z) (hc : Piece (gap G (t/s))) :
    Pays (blend s f g) t ((∫ x, f x) * ∫ z, gap G (t/s) z) := by
  refine ⟨_,(hf.pool hc s).int,hf.total hc s,?_⟩
  filter_upwards [hf.slices hg s,hf.slices (hg.shift (t/s)) s,hf.slices hc s] with x h₁ h₂ h₃
  have hh : blend s f g (x+t) = ∫ z, g (z+t/s) * f (x-s*z) := by
    unfold blend
    rw [← integral_add_right_eq_self (fun z => g z * f (x+t-s*z)) (t/s)]
    have he (z : ℝ) : x+t-s*(z+t/s) = x-s*z := by field_simp; ring
    simp only [he]
  rw [hh]
  apply Loss.mix h₁ h₂ h₃
  intro z
  have h := (Loss.exact (G z) (G (z+t/s))).mul (hf.pos (x-s*z))
  rw [hG,hG,mul_comm,mul_comm (f _),mul_comm (f _)] at h
  exact h

assert_kernel_only add
assert_kernel_only bound
assert_kernel_only left
assert_kernel_only right
end Pays
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
