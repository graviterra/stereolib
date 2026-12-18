import TetraStereo.Combinatorics.UniversalMolClarSupportCosts

/-! # Propagation of leakage into the smaller graphs

A two-neighbor deletion multiplies the *sum* of squared forbidden weights
by at most sixteen thirds in ambient coordinates. Combined with the
three-quarters overlap bound the recursion has multiplier four.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S : Finset V} {i a b : V} {x : Spin V} {f g k : Spin V → ℂ}

omit [DecidableEq V] [Fintype V] in
theorem mark_impossible (n : mark E S f x ≠ 0) : ¬ Admissible E S x := by
  intro h
  exact n (if_pos h)

theorem forced_cost (hi : i ∈ S) (only : ∀ j ∈ neighbours E S i, j = a ∨ j = b)
    (d : i ≠ a) (r : a ≠ b) (u : Uniform {i,a,b} x)
    (p : Uses (cut S i a) g) (c : f - project {i,a,b} f = attach i a g + attach i b k)
    (n : mark E (cut S i a) g x ≠ 0) :
    mark E (cut S i a) g x =
      Complex.normSq (f (flipAt a x) - project {i,a,b} f (flipAt i x)) ∧
    mark E S f (flipAt a x) = Complex.normSq (f (flipAt a x)) := by
  obtain ⟨h,t⟩ := uniform_three.mp u
  have m := mark_impossible n
  refine ⟨?_,if_neg (fun z => m (force_arm hi only d r t z))⟩
  have s := project_symmetric {i,a,b} f
  have e := congrFun c (flipAt a x)
  rw [Pi.sub_apply,s.flat u (show a ∈ ({i,a,b} : Finset V) by simp)
    (show i ∈ ({i,a,b} : Finset V) by simp)] at e
  rw [mark,if_neg m,e,norm_branch d r p h t]

theorem triple_cost (hi : i ∈ S) (only : ∀ j ∈ neighbours E S i, j = a ∨ j = b)
    (d : i ≠ a) (e : i ≠ b) (r : a ≠ b) (u : Uniform {i,a,b} x)
    (p : Uses (cut S i a) g) (q : Uses (cut S i b) k)
    (c : f - project {i,a,b} f = attach i a g + attach i b k) :
    3 * (mark E (cut S i a) g x + mark E (cut S i b) k x) ≤
    4 * ((mark E S f (flipAt i x) + mark E S f (flipAt a x) + mark E S f (flipAt b x)) +
      3 * Complex.normSq (project {i,a,b} f (flipAt i x))) := by
  refine layer_cost _ _ _ _ (zero_triple u d e r p q c)
    (mark_nonneg _ _ _ _) (mark_nonneg _ _ _ _) (mark_nonneg _ _ _ _)
    (forced_cost hi only d r u p c) ?_ ?_
  · have o := fun j h => (only j h).symm
    have t := forced_cost (f := f) (k := g) hi o e r.symm
      (by rwa [three_comm i a b]) q (by rw [three_comm i a b,c,add_comm])
    rwa [three_comm i a b] at t
  · intro m n
    exact if_neg (fun z => (either_arm hi only z).elim
      (mark_impossible m) (mark_impossible n))

theorem loss_triple (hi : i ∈ S) (only : ∀ j ∈ neighbours E S i, j = a ∨ j = b)
    (d : i ≠ a) (e : i ≠ b) (r : a ≠ b) (w : ({i,a,b} : Finset V) ⊆ S)
    (h : Regular S f) (p : Uses (cut S i a) g) (q : Uses (cut S i b) k)
    (c : f - project {i,a,b} f = attach i a g + attach i b k) :
    3 * (loss E (cut S i a) g + loss E (cut S i b) k) ≤ 16 * loss E S f := by
  have t := sum_le_sum (s := shell {i,a,b})
    (fun _ m => triple_cost hi only d e r (mem_shell.mp m) p q c)
  have l : ∑ x ∈ shell {i,a,b}, mark E S f x =
      ∑ x ∈ shell {i,a,b}, Complex.normSq (f x) := by
    refine sum_congr rfl fun x m => mark_absent hi ?_ f
    intro j hj
    obtain ⟨s,v⟩ := uniform_three.mp (mem_shell.mp m)
    rcases only j hj with rfl|rfl <;> assumption
  simp only [sum_add_distrib,← mul_sum,triple_inner d e r w h] at t
  rw [loss_branch d e r p,loss_branch e d r.symm q,three_comm i a b,loss,layer_three d e r]
  simp only [sum_add_distrib,l]
  linarith

theorem pair_cost (hi : i ∈ S) (only : ∀ j ∈ neighbours E S i, j = a)
    (d : i ≠ a) (u : Uniform {i,a} x) (p : Uses (cut S i a) g)
    (c : f - project {i,a} f = attach i a g) :
    mark E (cut S i a) g x ≤
      2 * (mark E S f (flipAt a x) + Complex.normSq (project {i,a} f (flipAt a x))) := by
  by_cases n : mark E (cut S i a) g x = 0
  · linarith [mark_nonneg E S f (flipAt a x),Complex.normSq_nonneg (project {i,a} f (flipAt a x))]
  have b := mark_impossible n
  have e := congrFun c (flipAt a x)
  rw [mark,if_neg b,← norm_attach_other d p (uniform_two.mp u),← e,Pi.sub_apply,
    mark,if_neg (fun z => b (only_arm hi only z)),sub_eq_add_neg]
  simpa only [Complex.normSq_neg] using
    norm_sum (f (flipAt a x)) (-project {i,a} f (flipAt a x))

theorem loss_single (hi : i ∈ S) (only : ∀ j ∈ neighbours E S i, j = a)
    (d : i ≠ a) (w : ({i,a} : Finset V) ⊆ S) (h : Regular S f)
    (p : Uses (cut S i a) g) (c : f - project {i,a} f = attach i a g) :
    loss E (cut S i a) g ≤ 4 * loss E S f := by
  have t := sum_le_sum (s := shell {i,a})
    (fun _ m => pair_cost hi only d (mem_shell.mp m) p c)
  have l : ∑ x ∈ shell {i,a}, mark E S f x = ∑ x ∈ shell {i,a}, Complex.normSq (f x) := by
    refine sum_congr rfl fun x m => mark_absent hi ?_ f
    intro j hj
    rw [only j hj]
    exact uniform_two.mp (mem_shell.mp m)
  have y := local_mass (h.project w) w (project_symmetric _ _)
    (show a ∈ ({i,a} : Finset V) by simp)
  rw [pair_card d,shell_project] at y
  rw [← mul_sum,sum_add_distrib] at t
  rw [loss_pair d p,loss,layer_two d,sum_add_distrib,l]
  have n : 0 ≤ ∑ x ∈ shell {i,a}, Complex.normSq (f x) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  linarith

assert_kernel_only loss_single
assert_kernel_only loss_triple
end
end TetraStereo.Clar.Support
