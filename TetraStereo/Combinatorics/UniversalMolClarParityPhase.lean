import TetraStereo.Combinatorics.UniversalMolClarParityOrientation

/-! # Rotating an arbitrary nonzero coordinate to the real axis -/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {D : Type*} {r : D} {s : Drop r} {z : Space (Axes r)}

def rotate (t : ℂ) : ℂ := conj t / (‖t‖ : ℂ)

theorem rotate_unit {t : ℂ} (ne : t ≠ 0) : Complex.normSq (rotate t) = 1 := by
  rw [rotate,Complex.normSq_div,Complex.normSq_conj,Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq,pow_two]
  exact div_self (by positivity)

theorem rotate_real (t : ℂ) : (rotate t * t).im = 0 := by
  rw [rotate,div_mul_eq_mul_div,←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_div,
    Complex.ofReal_im]

theorem rotate_pos {u : ℝ} (p : 0 < u) : rotate (u : ℂ) = 1 := by
  unfold rotate
  rw [Complex.conj_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_self]
  exact Complex.ofReal_ne_zero.mpr p.ne'

theorem rotate_cont {u : ℂ} (ne : u ≠ 0) : ContinuousAt rotate u := by
  unfold rotate
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ne)

theorem phase_exists (t : ℂ) : ∃ u : ℂ, Complex.normSq u = 1 ∧ (u * t).im = 0 := by
  by_cases n : t = 0
  · exact ⟨1,by simp,by simp [n]⟩
  exact ⟨rotate t,rotate_unit n,rotate_real _⟩

theorem reorient (s : Drop r) (e : z (root r) = 0) :
    ∃ (w : Space (Axes r)) (u : ℂ), w (root r) = 0 ∧ w (mark s) = 0 ∧
      Complex.normSq u = 1 ∧ emit r w = u • emit r z := by
  obtain ⟨u,p,t⟩ := phase_exists (emit r z s.val)
  let a := u • emit r z
  have a0 : a r = 0 := by simp [a,emit_root,e]
  exact ⟨slice r a,u,congrArg Complex.re a0,t,p,emit_slice (by rw [a0];rfl)⟩

def center (r : D) (a : D → ℂ) := slice r (rotate (a r) • a)

theorem emit_center (r : D) (a : D → ℂ) : emit r (center r a) = rotate (a r) • a :=
  emit_slice (rotate_real _)

theorem center_tendsto (p : z ∈ positive (Axes r)) :
    Tendsto (center r) (𝓝 (emit r z)) (𝓝 z) := by
  have k : emit r z r ≠ 0 := by
    rw [emit_root]
    exact Complex.ofReal_ne_zero.mpr (p _).ne'
  have lim : ContinuousAt (center r) (emit r z) :=
    (slice_cont r).continuousAt.comp
      (((rotate_cont k).comp (f := fun a : D → ℂ => a r) (continuous_apply r).continuousAt).smul continuousAt_id)
  have e : center r (emit r z) = z := by
    rw [center,emit_root,rotate_pos (p _),one_smul,slice_emit]
  simpa only [e] using lim.tendsto

assert_kernel_only center_tendsto
assert_kernel_only reorient
end
end TetraStereo.Clar.Parity
