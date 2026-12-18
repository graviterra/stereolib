import TetraStereo.Combinatorics.UniversalMolClarSixFixedSpace

/-! # Physical perturbations preserving the full fixed-pair XXZZ table -/
namespace TetraStereo.Clar.Patch50.FixedPair
open Six Quantum Cell
open scoped Classical
noncomputable section

theorem pair_weight {x y : Sites Idx} (h : Valid x y) : weight (pairWord x y) = 4 :=
  weight_pair h.1 (by decide) h.2.1 h.2.2

theorem hidden_zero {x y : Sites Idx} (valid : Valid x y) (i : Wide) :
    slopeMap (pairWord x y) (hidden i) = 0 := by
  rcases i with i|i
  · exact move_zero _ ((pair_weight valid).le.trans (by decide)) i
  obtain ⟨a,b,c⟩ := equations valid
  fin_cases i <;>
    simp only [hidden,Sum.elim_inr,extra,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ,spike,
      map_sub,map_add,map_smul,slope_single] <;>
    simp only [←Complex.coe_smul,smul_eq_mul,Complex.ofReal_ofNat]
  · exact sub_eq_zero.mpr a
  · exact sub_eq_zero.mpr b
  exact sub_eq_zero.mpr c

def Calibrated {r s : ℕ} (A : Ens Space r) (B : Ens Space s) :=
  ∀ x y, Valid x y → read A (matrix (pairWord x y)) = read B (matrix (pairWord x y))

theorem keep_calibrated : Preserves (Calibrated center) (combine hidden) := by
  intro x h a b valid
  exact (sub_eq_zero.mp ((h.read _).trans (combine_zero (hidden_zero valid) x))).symm

assert_kernel_only hidden_zero
assert_kernel_only keep_calibrated
end
end TetraStereo.Clar.Patch50.FixedPair
