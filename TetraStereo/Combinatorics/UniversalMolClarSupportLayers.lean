import TetraStereo.Combinatorics.UniversalMolClarSupportFluctuation

/-! # Binary words on two and three sites

A triple has a unique majority bit. Every nonconstant triple is therefore
a single flip away from a unique constant one. This partitions the ambient
sum into four equal-size classes.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [DecidableEq V] {i a b : V} {x : Spin V}

theorem uniform_two : Uniform {i,a} x ↔ x i = x a := by
  refine ⟨fun h => h _ (by simp) _ (by simp),fun h j m k n => ?_⟩
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl|rfl <;> rcases n with rfl|rfl <;> simp_all

theorem uniform_three : Uniform {i,a,b} x ↔ x i = x a ∧ x i = x b := by
  refine ⟨fun h => ⟨h _ (by simp) _ (by simp),h _ (by simp) _ (by simp)⟩,
    fun h j m k n => ?_⟩
  simp only [mem_insert,mem_singleton] at m n
  have t : ∀ l, l = i ∨ l = a ∨ l = b → x i = x l := by
    rintro l (rfl|rfl|rfl)
    · rfl
    · exact h.1
    · exact h.2
  exact (t _ m).symm.trans (t _ n)

theorem three_comm (i a b : V) : ({i,b,a} : Finset V) = {i,a,b} := by
  ext
  simp [or_comm]

variable [Fintype V]

theorem shift_layer (K : Finset V) (i : V) (p : Spin V → ℝ) :
    (∑ x ∈ shell K, p (flipAt i x)) = ∑ x, if Uniform K (flipAt i x) then p x else 0 := by
  rw [shell,sum_filter,← real_flip i (fun x => if Uniform K (flipAt i x) then p x else 0)]
  simp only [flip_twice]

theorem layer_two (d : i ≠ a) (p : Spin V → ℝ) :
    (∑ x, p x) = ∑ x ∈ shell {i,a}, (p x + p (flipAt a x)) := by
  rw [sum_add_distrib,shift_layer,shell,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [uniform_two,flip_away d,flip_here]
  cases x i <;> cases x a <;> simp

theorem layer_three (d : i ≠ a) (e : i ≠ b) (r : a ≠ b) (p : Spin V → ℝ) :
    (∑ x, p x) = ∑ x ∈ shell {i,a,b},
      (p x + (p (flipAt i x) + p (flipAt a x) + p (flipAt b x))) := by
  simp only [sum_add_distrib,shift_layer]
  rw [shell,sum_filter]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [uniform_three,flip_away d,flip_away d.symm,flip_away e,flip_away e.symm,
    flip_away r,flip_away r.symm,flip_here]
  cases x i <;> cases x a <;> cases x b <;> simp

theorem residual_two (d : i ≠ a) (p : Spin V → ℝ) (h : ∀ x, p (flipAt a x) = p x) :
    (∑ x, p x) = 2 * ∑ x ∈ shell {i,a}, p x := by
  rw [layer_two d p]
  simp only [h,sum_add_distrib,two_mul]

theorem residual_three (d : i ≠ a) (e : i ≠ b) (r : a ≠ b)
    (p : Spin V → ℝ) (h : ∀ x, p (flipAt i x) = p x) (k : ∀ x, p (flipAt a x) = p x) :
    (∑ x, p x) = 4 * ∑ x ∈ shell {i,a,b}, p x := by
  let q := fun x => if Uniform {i,a,b} x then p x else 0
  have t : (∑ x, q x) = ∑ x, q (flipAt i (flipAt a x)) := by
    rw [real_flip a (fun x => q (flipAt i x)),real_flip]
  have u : (∑ x ∈ shell {i,a,b}, p (flipAt b x)) = ∑ x ∈ shell {i,a,b}, p x := by
    rw [shift_layer,shell,sum_filter]
    change _ = ∑ x, q x
    rw [t]
    apply sum_congr rfl
    intro x _
    simp only [q,h,k,uniform_three,flip_away d,flip_away d.symm,flip_away e,
      flip_away e.symm,flip_away r,flip_away r.symm,flip_here]
    cases x i <;> cases x a <;> cases x b <;> simp
  rw [layer_three d e r p]
  simp only [h,k,sum_add_distrib,u]
  ring

assert_kernel_only layer_two
assert_kernel_only layer_three
assert_kernel_only residual_three
end
end TetraStereo.Clar.Support
