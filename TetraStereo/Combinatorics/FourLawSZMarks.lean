import TetraStereo.Combinatorics.FourLawSZMixed
import TetraStereo.Combinatorics.FourLawSZShiftOrbit

/-! Recover the ordinary marked correlations from signed measurements. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset Midpoint Select
noncomputable section
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {v w : ZMod p → Bool}

theorem pair_formula (v : ZMod p → Bool) (j : ZMod p) :
    4 * (pairs (ones v) j : ℝ) = Select.read [0,j] 1 v + 4 * wt v - p := by
  have sh : (∑ a, raw (a+j) v) = wt v :=
    Equiv.sum_comp (Equiv.addRight j) (fun a => raw a v)
  have e : 4 * (pairs (ones v) j : ℝ) = Select.read [0,j] 1 v +
      2 * wt v + 2 * (∑ a, raw (a+j) v) - ∑ _ : ZMod p, (1:ℝ) := by
    simp only [pairs, Int.cast_sum, Select.read, feature, trans, wt, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [cons_prod, nil_prod, orient, Bool.false_eq_true, ↓reduceIte, step, Units.val_one,
      mul_one, zero_add, add_zero, tick, ones, mem_filter, mem_univ, true_and]
    cases h : v b <;> cases k : v (b+j) <;> norm_num [raw, spin, h, k]
  rw [e,sh,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem pairs_eq (h : profile v = profile w) (hs : wt v = wt w) :
    pairs (ones v) = pairs (ones w) := by
  funext j
  have hr : Select.read [0,j] 1 v = Select.read [0,j] 1 w :=
    Complex.ofReal_injective (congrFun (congrFun h 0) j)
  have e : (pairs (ones v) j : ℝ) = (pairs (ones w) j : ℝ) := by
    apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
    rw [pair_formula,pair_formula,hs,hr]
  exact_mod_cast e

private theorem light_unroll (v : ZMod p → Bool) (d : Steps p) (i : Channel p 3) :
    light 3 v d i =
      ∑ b, (product i.val (fun j => v (b + j*d.toMul.val)) : ℂ) := by
  rw [light,feature,trans,Complex.ofReal_sum]
  refine Fintype.sum_equiv d.toMul.mulRight _ _ fun b => ?_
  apply congrArg Complex.ofReal
  apply congrArg (product i.val)
  funext j
  simp [step,orient,add_mul,show d.toMul.mulRight b = b*d.toMul.val from rfl]

private theorem double_tick (v : ZMod p → Bool) (j : ZMod p) :
    2 * (tick (ones v) j : ℂ) = (spin (v j) : ℂ) + 1 := by
  cases h : v j <;> norm_num [tick,ones,h,spin]

/-- The empty channel and all seven nonempty sublists contribute, with
multiplicity even at repeated offsets. -/
theorem marks_formula (v : ZMod p → Bool) (d : Steps p) (j : ZMod p) :
    8 * (marks (ones v) d.toMul.val j : ℂ) =
      light 3 v d ⟨[],by simp⟩ +
      light 3 v d ⟨[0],by simp⟩ +
      light 3 v d ⟨[1],by simp⟩ +
      light 3 v d ⟨[j],by simp⟩ +
      light 3 v d ⟨[0,1],by simp⟩ +
      light 3 v d ⟨[0,j],by simp⟩ +
      light 3 v d ⟨[1,j],by simp⟩ +
      light 3 v d ⟨[0,1,j],by simp⟩ := by
  simp only [marks,Int.cast_sum,mul_sum,light_unroll,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [Int.cast_mul,cons_prod,nil_prod,mul_one,zero_mul,one_mul,add_zero,
    Complex.ofReal_mul,Complex.ofReal_one]
  have mult (x y z : ℂ) : 8 * (x * y * z) = (2*x) * (2*y) * (2*z) := by ring
  rw [mult,double_tick,double_tick,double_tick]
  ring

theorem marks_component (v : ZMod p → Bool) (s : AddChar (Steps p) ℂ) (j : ZMod p) :
    8 * (∑ d : Steps p, s d * (marks (ones v) d.toMul.val j : ℂ)) =
      coeff (light 3 v) s ⟨[],by simp⟩ +
      coeff (light 3 v) s ⟨[0],by simp⟩ +
      coeff (light 3 v) s ⟨[1],by simp⟩ +
      coeff (light 3 v) s ⟨[j],by simp⟩ +
      coeff (light 3 v) s ⟨[0,1],by simp⟩ +
      coeff (light 3 v) s ⟨[0,j],by simp⟩ +
      coeff (light 3 v) s ⟨[1,j],by simp⟩ +
      coeff (light 3 v) s ⟨[0,1,j],by simp⟩ := by
  simp only [coeff,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_left_comm,marks_formula]
  simp only [mul_add]

theorem marks_eq (s : AddChar (Steps p) ℂ)
    (h : ∀ i, coeff (light 3 v) s i = coeff (light 3 w) s i) (j : ZMod p) :
    (∑ d : Steps p, s d * (marks (ones v) d.toMul.val j : ℂ)) =
      ∑ d : Steps p, s d * (marks (ones w) d.toMul.val j : ℂ) := by
  apply mul_left_cancel₀ (by norm_num : (8:ℂ) ≠ 0)
  simp only [marks_component,h]

theorem marks_zero (s : AddChar (Steps p) ℂ)
    (h : ∀ i, coeff (light 3 v) s i = 0) (j : ZMod p) :
    (∑ d : Steps p, s d * (marks (ones v) d.toMul.val j : ℂ)) = 0 := by
  apply mul_left_cancel₀ (by norm_num : (8:ℂ) ≠ 0)
  simp only [marks_component,h,add_zero,mul_zero]

assert_kernel_only pairs_eq
assert_kernel_only marks_eq
assert_kernel_only marks_zero
#print axioms pairs_eq
#print axioms marks_eq
#print axioms marks_zero

end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
