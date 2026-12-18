import TetraStereo.Combinatorics.UniversalMolClarSixEightCompletion

/-! # A real common factor for two reflected polynomials
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q H : ℂ[X]}

theorem fixed (r : Reflect P) : mate P = P := by
  ext i
  rw [mate,coeff_map,reflected_coeff r]

theorem fixed_iff : mate P = P ↔ Reflect P := by
  refine ⟨fun h z => ?_,fixed⟩
  simpa only [h,starRingEnd_self_apply] using (mate_eval P (conj z)).symm

theorem real_cancel (h : H ≠ 0) (a : Reflect H) (b : Reflect (H*P)) : Reflect P := by
  have e : mate H * mate P = H * P := by
    rw [←fixed b]
    exact (Polynomial.map_mul _).symm
  rw [fixed a] at e
  exact fixed_iff.mp (mul_left_cancel₀ h e)

theorem real_multiple (h : H ≠ 0) (u : mate H ∣ H) :
    ∃ a : ℂ, a ≠ 0 ∧ Reflect (C a * H) := by
  obtain ⟨b,e⟩ := scalar_factor u (mate_live h) h (mate_deg H).ge
  obtain ⟨j,t⟩ : ∃ j, H.coeff j ≠ 0 := by
    by_contra! q
    exact h (by ext j;rw [q,coeff_zero])
  refine ⟨conj (H.coeff j),by simpa using t,?_⟩
  have d := congrArg (fun V : ℂ[X] => V.coeff j) e
  dsimp only at d
  rw [coeff_C_mul,mate,coeff_map] at d
  apply fixed_iff.mp
  rw [mate,Polynomial.map_mul,map_C,starRingEnd_self_apply,←mate]
  calc
    _ = C (conj (H.coeff j)) * (C b * mate H) := by
      rw [←mul_assoc,←map_mul,mul_comm (conj _),←d]
    _ = _ := by rw [←e]

assert_kernel_only real_multiple
end
end TetraStereo.Clar.Six.Eight
