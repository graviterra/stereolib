import TetraStereo.Combinatorics.UniversalMolClarPhysicalAmend

/-! # A single real residual for every pair of states sharing Z

When two repeated binary columns account for the whole kernel, one
real direction describes every possible change in the X/Z tables.
This also controls general real-linear functionals of the intensity.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum MvPolynomial Columns
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {d e : Double E}
  {f g : Poly (Sites I)}

theorem intensity_real (h : Stripe.PhysicalData E f) : bar f = f := by
  obtain ⟨J,_,A,_,_,rfl⟩ := h
  simp only [Stripe.raw,intensity,map_one,one_mul,map_sum,normSq,map_mul,twice]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem residual (loss : SingleLoss d e)
    (h : Stripe.PhysicalData E f) (k : Stripe.PhysicalData E g)
    (z : ∀ x, Stripe.sample (pt x) f = Stripe.sample (pt x) g) :
    ∃ c : ℝ, f-g = c • (column d - column e) := by
  have u (x) : eval (pt x) f = eval (pt x) g :=
    (h.re _ (point_grid x)).symm.trans
      ((congrArg Complex.ofReal (z x)).trans (k.re _ (point_grid x)))
  obtain ⟨c,p⟩ := loss.residual h.generated k.generated u
  by_cases m : column d - column e = 0
  · exact ⟨0,by rw [p,m,mul_zero,smul_zero]⟩
  have b := congrArg bar p
  rw [map_sub,intensity_real h,intensity_real k,p,map_mul,
    show bar (C c : Poly (Sites I)) = C (conj c) by simp [bar],
    map_sub,show bar (column d) = column d by rw [column,map_mul,bar_dimer,bar_dimer],
    show bar (column e) = column e by rw [column,map_mul,bar_dimer,bar_dimer]] at b
  have q := congrArg (eval (fun _ : Sites I => (0:ℂ))) (mul_right_cancel₀ m b.symm)
  rw [eval_C,eval_C] at q
  exact ⟨c.re,by rw [p,←Complex.coe_smul,Complex.conj_eq_iff_re.mp q,smul_eq_C_mul]⟩

variable [DecidableEq I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

theorem residual_line (loss : SingleLoss d e)
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) (z : SameZ A B) :
    ∃ c : ℝ, portrait A - portrait B = c • (column d - column e) :=
  residual loss (represented ha ma) (represented hb mb) (same_z.mp z)

theorem relative_line (loss : SingleLoss d e)
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) (z : SameZ A B)
    {u v} {V : Ens (Bits I) u} {W : Ens (Bits I) v}
    (hv : Support.Drawn E V) (mv : read V eye = 1)
    (hw : Support.Drawn E W) (mw : read W eye = 1) (t : SameZ V W) (n : ¬Tables V W) :
    ∃ c : ℝ, portrait A - portrait B = c • (portrait V - portrait W) := by
  obtain ⟨a,p⟩ := residual_line loss ha ma hb mb z
  obtain ⟨b,q⟩ := residual_line loss hv mv hw mw t
  have pos : b ≠ 0 := by
    intro h
    rw [h,zero_smul,sub_eq_zero] at q
    exact n (all_events.mpr fun _ => by rw [q])
  exact ⟨a/b,by rw [p,q,smul_smul,div_mul_cancel₀ _ pos]⟩

assert_kernel_only residual
assert_kernel_only residual_line
assert_kernel_only relative_line
end
end TetraStereo.Clar.Physical
