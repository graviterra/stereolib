import TetraStereo.Combinatorics.UniversalMolClarSupportForbidden

/-! # Single and double forbidden costs on one Hamming layer

One forbidden branch incurs a weighted triangle bound. If both branches
are forbidden, the whole layer is forbidden, and removing its symmetric
part is a contraction. The two estimates give a joint factor four over
three after summing, in place of the naive factor two.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
theorem one_cost (z w : ℂ) :
    3 * Complex.normSq (z-w) ≤ 4 * (Complex.normSq z + 3 * Complex.normSq w) := by
  have h := Complex.normSq_nonneg (z+3*w)
  rw [Complex.normSq_add,map_mul] at h
  rw [Complex.normSq_sub]
  norm_num at h ⊢
  linarith

theorem layer_contract (z u v w : ℂ) (e : z + u + v = 3 * w) :
    Complex.normSq (u-w) + Complex.normSq (v-w) ≤
      Complex.normSq z + Complex.normSq u + Complex.normSq v := by
  have a : (z * conj w).re + (u * conj w).re + (v * conj w).re =
      3 * Complex.normSq w := by
    rw [← Complex.add_re,← Complex.add_re,← add_mul,← add_mul,e,mul_assoc]
    have c : w * conj w = (Complex.normSq w : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self,mul_comm]
    rw [c]
    norm_num
  have p := Complex.normSq_nonneg (z-w)
  rw [Complex.normSq_sub] at p
  rw [Complex.normSq_sub,Complex.normSq_sub]
  linarith [Complex.normSq_nonneg w]

theorem layer_cost (z u v w : ℂ) (e : z + u + v = 3 * w)
    {p q l m n : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (a : p ≠ 0 → p = Complex.normSq (u-w) ∧ m = Complex.normSq u)
    (b : q ≠ 0 → q = Complex.normSq (v-w) ∧ n = Complex.normSq v)
    (c : p ≠ 0 → q ≠ 0 → l = Complex.normSq z) :
    3 * (p+q) ≤ 4 * ((l+m+n) + 3 * Complex.normSq w) := by
  by_cases h : p = 0
  · by_cases k : q = 0
    · linarith [Complex.normSq_nonneg w]
    obtain ⟨y,t⟩ := b k
    linarith [one_cost v w]
  obtain ⟨x,r⟩ := a h
  by_cases k : q = 0
  · linarith [one_cost u w]
  obtain ⟨y,t⟩ := b k
  linarith [layer_contract z u v w e,c h k,Complex.normSq_nonneg w]

variable {V : Type*} [DecidableEq V] [Fintype V] {S : Finset V}
  {i a b : V} {x : Spin V} {f g k : Spin V → ℂ}

theorem zero_triple (u : Uniform {i,a,b} x) (d : i ≠ a) (e : i ≠ b) (r : a ≠ b)
    (p : Uses (cut S i a) g) (q : Uses (cut S i b) k)
    (c : f - project {i,a,b} f = attach i a g + attach i b k) :
    f (flipAt i x) + f (flipAt a x) + f (flipAt b x) =
      3 * project {i,a,b} f (flipAt i x) := by
  obtain ⟨h,t⟩ := uniform_three.mp u
  have s := project_symmetric {i,a,b} f
  have ua : a ∈ ({i,a,b} : Finset V) := by simp
  have ub : b ∈ ({i,a,b} : Finset V) := by simp
  have ui : i ∈ ({i,a,b} : Finset V) := by simp
  have g₁ := congrFun c (flipAt i x)
  have g₂ := congrFun c (flipAt a x)
  have g₃ := congrFun c (flipAt b x)
  rw [Pi.sub_apply,Pi.add_apply,attach_center d p h,attach_center e q t] at g₁
  rw [Pi.sub_apply,Pi.add_apply,s.flat u ua ui,attach_other d p h,attach_skip d r.symm t] at g₂
  rw [Pi.sub_apply,Pi.add_apply,s.flat u ub ui,attach_other e q t,attach_skip e r h] at g₃
  linear_combination g₁ + g₂ + g₃

assert_kernel_only one_cost
assert_kernel_only layer_contract
assert_kernel_only layer_cost
assert_kernel_only zero_triple
end
end TetraStereo.Clar.Support
