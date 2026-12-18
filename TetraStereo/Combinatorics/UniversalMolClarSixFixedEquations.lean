import TetraStereo.Combinatorics.UniversalMolClarSixFixedRows

/-! # Three physical identities for the fixed X pair -/
namespace TetraStereo.Clar.Patch50.FixedPair
open Six Quantum
noncomputable section

def response (x y : Sites Idx) (j : Fin 39) := (trade j).delta (pairWord x y)

theorem equations {x y : Sites Idx} (h : Valid x y) :
    4 * response x y 10 + response x y 32 = response x y 9 + 4 * response x y 33 ∧
    4 * response x y 8 + response x y 20 = response x y 7 + 4 * response x y 21 ∧
    16 * response x y 16 + 4 * response x y 18 + 4 * response x y 22 =
      16 * response x y 17 + response x y 24 := by
  obtain ⟨c9,c10,c32,c33,c7,c8,c20,c21,c16,c17,c18,c22,c24⟩ := counts
  obtain ⟨p,q,r⟩ := relations x y
  have a : (diff 10 x y : ℂ) + diff 32 x y = diff 9 x y + (diff 33 x y : ℂ) := by
    exact_mod_cast p
  have b : (diff 8 x y : ℂ) + diff 20 x y = diff 7 x y + (diff 21 x y : ℂ) := by
    exact_mod_cast q
  have c : (diff 16 x y : ℂ) + diff 18 x y + diff 22 x y = diff 17 x y + (diff 24 x y : ℂ) := by
    exact_mod_cast r
  refine ⟨?_,?_,?_⟩ <;>
    apply mul_left_cancel₀ (sign_ne h) <;>
    simp only [mul_add,mul_left_comm (sign x y) (4:ℂ),mul_left_comm (sign x y) (16:ℂ),
      response,pair_delta h,multiplier,gain,c9,c10,c32,c33,c7,c8,c20,c21,c16,c17,c18,c22,c24]
  · linear_combination ((2:ℂ)⁻¹)^25 * 2^6 * a
  · linear_combination ((2:ℂ)⁻¹)^25 * 2^6 * b
  linear_combination ((2:ℂ)⁻¹)^25 * 2^8 * c

assert_kernel_only equations
end
end TetraStereo.Clar.Patch50.FixedPair
