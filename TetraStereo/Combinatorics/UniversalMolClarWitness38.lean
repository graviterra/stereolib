import TetraStereo.Combinatorics.UniversalMolClarBounds38

/-! # An explicit exceptional table

Use the all-equal string as the unit-amplitude anchor. One pair
enters as a sum, the other as an imaginary difference. Exchange
their roles for the second conjugate pair.
-/
namespace TetraStereo.Clar.Patch38
open Matching Columns Finset MvPolynomial
open scoped Classical
noncomputable section

def sample (i j k l : Draw) : Form :=
  C (2:ℂ)⁻¹ * (dimer i.val + dimer j.val + C Complex.I * (dimer k.val - dimer l.val))

def ψ := sample p q r s
def φ := sample r s p q

theorem sample_mem (i j k l : Draw) : BondSpace G.edge (sample i j k l) := by
  have h (a : Draw) : BondSpace G.edge (dimer a.val) := .atom ⟨_,a.property,rfl⟩
  rw [sample,sub_eq_add_neg,←neg_one_mul (dimer l.val),←map_one C,←map_neg]
  exact .scale _ (.add (.add (h _) (h _)) (.scale _ (.add (h _) (.scale _ (h _)))))

theorem sample_base (i j k l : Draw) : Based (pt (fun _ => false)) (sample i j k l) := by
  simp [Based,sample,eval_dimer,fits]
  norm_num

theorem sample_sq (i j k l : Draw) :
    normSq (sample i j k l) = (C (2:ℂ)⁻¹)^2 *
      ((dimer i.val + dimer j.val)^2 + (dimer k.val - dimer l.val)^2) := by
  have cc : bar (C Complex.I : Form) = -C Complex.I := by simp [bar]
  have re : bar (C (2:ℂ)⁻¹ : Form) = C (2:ℂ)⁻¹ := by simp [bar,map_ofNat]
  have sq : (C Complex.I : Form) ^ 2 = -1 := by rw [←map_pow,Complex.I_sq,map_neg,map_one]
  simp only [normSq,sample,map_add,map_sub,map_mul,re,cc,bar_dimer]
  linear_combination -(C (2:ℂ)⁻¹)^2 * (dimer k.val - dimer l.val)^2 * sq

theorem discrepancy :
    normSq ψ - normSq φ = column (duo p q) - column (duo r s) := by
  rw [ψ,φ,sample_sq,sample_sq,←factor p.val q.val (duo p q) rfl,←factor r.val s.val (duo r s) rfl]
  have half : 4 * (C (2:ℂ)⁻¹ : Form)^2 = 1 := by
    rw [←map_pow,←map_ofNat C 4,←map_mul];norm_num
  linear_combination (dimer p.val*dimer q.val-dimer r.val*dimer s.val) * half

theorem exceptional : Four (fun _ => false) ψ φ := by
  have ne : normSq ψ ≠ normSq φ :=
    fun e => loss.ne (Stripe.column_inj chart (sub_eq_zero.mp (discrepancy.symm.trans (sub_eq_zero.mpr e))))
  have h : Ear.Test Ear.Equal ψ φ := by
    intro z
    have k := congrArg (eval (pt z)) discrepancy
    simp only [map_sub,map_mul,corner,loss.same,sub_self,normSq,
      evalBar (realGrid (point_grid z))] at k
    exact square_eq.mp (sub_eq_zero.mp k)
  have u : Based (pt (fun _ => false)) ψ := sample_base _ _ _ _
  have v : Based (pt (fun _ => false)) φ := sample_base _ _ _ _
  obtain ⟨a,ha⟩ : ∃ a : Coeff G.edge, wave a = ψ := (sample_mem p q r s).synth
  obtain ⟨b,hb⟩ : ∃ b : Coeff G.edge, wave b = φ := (sample_mem r s p q).synth
  rw [←ha,←hb] at ne h ⊢
  have gap : Gap a b := by
    refine ⟨?_,ne⟩
    unfold EqualZ
    rw [←wave_eval,←wave_eval]
    exact h
  exact gap.four (ha.symm ▸ u) (hb.symm ▸ v)

assert_kernel_only discrepancy
assert_kernel_only exceptional
end
end TetraStereo.Clar.Patch38
