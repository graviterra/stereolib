import TetraStereo.Combinatorics.UniversalMolClarSixSelectSignals

/-! # Product functionals of the two disk coordinates
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

variable {x y : ℝ} {z w : ℂ} {M : Obs State}
theorem to_pair {H : Type*} [Fintype H] (D N : Obs H) : pair D N = Six.pairing N D := rfl


theorem form_eq (e : pair (block x y z) M = pair (block x y w) M) :
    (z.re : ℂ) * pair (block 0 0 1) M + (z.im : ℂ) * pair (block 0 0 Complex.I) M =
    (w.re : ℂ) * pair (block 0 0 1) M + (w.im : ℂ) * pair (block 0 0 Complex.I) M := by
  have k := e
  simp only [to_pair] at k ⊢
  rw [decompose,decompose _ _ w] at k
  simp only [map_add,map_smul] at k
  simp only [←Complex.coe_smul,smul_eq_mul] at k
  rw [add_assoc (_+_),add_assoc (_+_),add_right_inj] at k
  exact k

theorem sym_im {L : Sites Idx → Obs Bool} (h : ∀ i, Quantum.Sym (L i)) :
    pair (block 0 0 Complex.I) (tens L) = 0 := by
  have even (s t : State) : tens L s t = tens L t s := by
    apply prod_congr rfl
    intro i _
    have g := h i
    unfold Quantum.Sym at g
    cases s i <;> cases t i <;> simp [g]
  have odd (s t : State) : block 0 0 Complex.I s t = -block 0 0 Complex.I t s := by
    simp only [block,Complex.ofReal_zero,Complex.conj_I]
    ring
  have m : pair (block 0 0 Complex.I) (tens L) = -pair (block 0 0 Complex.I) (tens L) := by
    unfold Quantum.pair
    conv_lhs => rw [sum_comm]
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro t _
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro s _
    rw [odd s t,even s t,neg_mul]
  linear_combination m / 2

theorem determined_re (d : pair (block 0 0 1) M ≠ 0) (k : pair (block 0 0 Complex.I) M = 0)
    (e : pair (block x y z) M = pair (block x y w) M) : z.re = w.re := by
  have f := form_eq e
  rw [k,mul_zero,mul_zero,add_zero,add_zero] at f
  exact Complex.ofReal_injective (mul_right_cancel₀ d f)

theorem determined_im (d : pair (block 0 0 Complex.I) M ≠ 0) (k : z.re = w.re)
    (e : pair (block x y z) M = pair (block x y w) M) : z.im = w.im := by
  have f := form_eq e
  rw [k,add_right_inj] at f
  exact Complex.ofReal_injective (mul_right_cancel₀ d f)

theorem cell_sym (n m : ℕ) : Quantum.Sym (cell (ratio false n m)) := by
  simp [Quantum.Sym,cell,Physical.projector,localRow,ratio]

theorem hold_eye (t : Knobs) : pair (block 0 0 Complex.I) (held pivot eye t) = 0 := by
  refine sym_im (L := Function.update (cell ∘ ratios false t) pivot eye) ?_
  intro i
  by_cases p : i = pivot
  · rw [p,Function.update_self]
    simp [Quantum.Sym,eye]
  rw [Function.update_of_ne p]
  exact cell_sym _ _

assert_kernel_only determined_re
assert_kernel_only determined_im
assert_kernel_only hold_eye
end
end TetraStereo.Clar.Patch50.Rigidity
