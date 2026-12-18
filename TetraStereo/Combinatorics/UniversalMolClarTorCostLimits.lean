import TetraStereo.Combinatorics.UniversalMolClarTorCostCell

/-! # Selection rules on one block

At most one physical spin off the Z axis cannot reveal a
logical off-diagonal entry. With total spin weight at most
three only the antisymmetric cross entry can appear, and it
too disappears at weight two.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {w : Probe}

theorem diagonal (z : ZWord w) : Diagonal (cell w) := by
  intro s t n
  rw [cell,pull,form]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases h : x = y
  · rw [h,local_real,local_disjoint n,zero_mul]
  rw [diagonal_matrix z x y h,mul_zero]

theorem off_zero (p : Circle.moment 1 w = Circle.moment (-1) w)
    (q : Circle.moment Complex.I w = Circle.moment (-Complex.I) w) : Diagonal (cell w) := by
  have a := symmetric_sum w p
  have b := skew_difference w q
  intro s t n
  cases s <;> cases t
  · exact (n rfl).elim
  · linear_combination a / 2 + b / 2
  · linear_combination a / 2 - b / 2
  exact (n rfl).elim

theorem zero_of_moments (p : ∀ u, Circle.moment u w = 0) : cell w = 0 := by
  have e := off_zero (w := w) (by rw [p,p]) (by rw [p,p])
  have z : (Complex.normSq Circle.normalize : ℂ) ≠ 0 := by rw [Circle.normalize_norm];norm_num
  have a := p 0
  have b := p 1
  rw [response] at a b
  have g := (mul_eq_zero.mp a).resolve_left z
  have t := (mul_eq_zero.mp b).resolve_left z
  simp only [zero_mul,map_zero,add_zero] at g
  simp only [g,e false true (by decide),e true false (by decide),map_one,one_mul,mul_zero,
    add_zero,zero_add] at t
  have u := (mul_eq_zero.mp t).resolve_left (mul_ne_zero (inv_ne_zero unitV_ne) (inv_ne_zero unitV_ne))
  funext s t
  cases s <;> cases t
  · exact g
  · exact e _ _ (by decide)
  · exact e _ _ (by decide)
  exact u

theorem single_flip (e : other Z w = 1) : cell w = 0 :=
  zero_of_moments (fun u => (Circle.invariant u).cancel (a := Z) (by decide) (.inl e))

theorem few_flips (le : other Z w ≤ 1) : Diagonal (cell w) := by
  rcases Nat.eq_zero_or_pos (other Z w) with a|a
  · exact diagonal (common_of_other a)
  rw [single_flip (by omega : other Z w = 1)]
  exact fun _ _ _ => rfl

theorem single_spin (e : Quantum.weight w = 1) : cell w = 0 := by
  by_cases z : other Z w = 1
  · exact single_flip z
  have a := split_weight (w := w) (show Z ≠ one by decide)
  have b := split_weight (w := w) (show X ≠ one by decide)
  have d := partition_weight w
  exact zero_of_moments (fun u =>
    (Circle.invariant u).cancel (a := X) (by decide) (.inl (by omega)))

theorem two_spins (le : Quantum.weight w ≤ 2) : Diagonal (cell w) :=
  off_zero (Circle.all_two (by simp) (by simp) le)
    (Circle.all_two (by simp) (by simp) le)

theorem three_spins (le : Quantum.weight w ≤ 3) :
    cell w false true + cell w true false = 0 :=
  symmetric_sum w (Circle.all_three (by simp) (by simp) (by simp) le)

theorem zero_spin (e : Quantum.weight w = 0) : cell w = eye := by
  have k : w = fun _ => one := by
    funext i
    by_contra n
    have u : i ∈ univ.filter (fun j => w j ≠ one) := mem_filter.mpr ⟨mem_univ i,n⟩
    exact notMem_empty i (card_eq_zero.mp e ▸ u)
  rw [k,identity]

assert_kernel_only few_flips
assert_kernel_only single_spin
assert_kernel_only two_spins
assert_kernel_only three_spins
end
end TetraStereo.Clar.TorCost
