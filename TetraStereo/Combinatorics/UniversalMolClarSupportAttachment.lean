import TetraStereo.Combinatorics.UniversalMolClarSupportShells

/-! # Costs of one and two overlapping dimer embeddings

Each unnormalized singlet pair contributes a factor one half to the
squared ambient norm. The simultaneous embedding of two branches has
squared operator norm at most three quarters.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [DecidableEq V] {S : Finset V}
  {i a b : V} {x : Spin V} {f g : Spin V → ℂ}

theorem Uses.first (h : Uses (cut S i a) f) : ∀ x, f (flipAt i x) = f x :=
  h.away _ (by simp [cut])

theorem Uses.second (h : Uses (cut S i a) f) : ∀ x, f (flipAt a x) = f x :=
  h.away _ (by simp [cut])

theorem attach_other (d : i ≠ a) (h : Uses (cut S i a) f) (t : x i = x a) :
    attach i a f (flipAt a x) = parity (x i) * f x := by
  rw [attach,h.second,flip_away d,flip_here,← t,bracket_other]

theorem attach_center (d : i ≠ a) (h : Uses (cut S i a) f) (t : x i = x a) :
    attach i a f (flipAt i x) = -(parity (x i) * f x) := by
  rw [attach,h.first,flip_away d.symm,flip_here,← t,bracket_swap,bracket_other,neg_mul]

theorem norm_attach_other (d : i ≠ a) (h : Uses (cut S i a) f) (t : x i = x a) :
    Complex.normSq (attach i a f (flipAt a x)) = Complex.normSq (f x) := by
  rw [attach_other d h t,map_mul,norm_sign,one_mul]

theorem attach_skip (d : i ≠ b) (e : a ≠ b) (t : x i = x a) (f : Spin V → ℂ) :
    attach i a f (flipAt b x) = 0 :=
  attach_same (by rw [flip_away d,flip_away e,t])

theorem norm_branch (d : i ≠ a) (r : a ≠ b) (u : Uses (cut S i a) f)
    (h : x i = x a) (t : x i = x b) :
    Complex.normSq ((attach i a f + attach i b g) (flipAt a x)) =
      Complex.normSq (f x) := by
  rw [Pi.add_apply,attach_skip d r.symm t,add_zero,norm_attach_other d u h]

theorem norm_sum (z w : ℂ) :
    Complex.normSq (z+w) ≤ 2 * (Complex.normSq z + Complex.normSq w) := by
  have t := Complex.normSq_nonneg (z-w)
  rw [Complex.normSq_sub] at t
  rw [Complex.normSq_add]
  linarith

theorem overlap_word (d : i ≠ a) (e : i ≠ b) (r : a ≠ b)
    (u : Uses (cut S i a) f) (v : Uses (cut S i b) g)
    (h : x i = x a) (t : x i = x b) :
    let q := fun z => Complex.normSq ((attach i a f + attach i b g) z)
    q x + (q (flipAt i x) + q (flipAt a x) + q (flipAt b x)) ≤
      3 * (Complex.normSq (f x) + Complex.normSq (g x)) := by
  dsimp only
  rw [norm_branch d r u h t,add_comm (attach i a f),norm_branch e r.symm v t h,
    Pi.add_apply,attach_same h,attach_same t,zero_add,map_zero,zero_add,
    Pi.add_apply,attach_center e v t,attach_center d u h,← neg_add,← mul_add,
    Complex.normSq_neg,map_mul,norm_sign,one_mul]
  linarith [norm_sum (g x) (f x)]

variable [Fintype V]

theorem mass_pair (d : i ≠ a) (h : Uses (cut S i a) f) :
    mass (attach i a f) = (1/2) * mass f := by
  have t := residual_two d (fun x => Complex.normSq (f x))
    (fun x => congrArg _ (h.second x))
  rw [mass,layer_two d,mass,t,← mul_assoc]
  norm_num
  refine sum_congr rfl ?_
  intro x hx
  have p := uniform_two.mp (mem_shell.mp hx)
  rw [attach_same p,map_zero,zero_add,norm_attach_other d h p]

theorem mass_branch (d : i ≠ a) (e : i ≠ b) (r : a ≠ b)
    (u : Uses (cut S i a) f) :
    mass f = 4 * ∑ x ∈ shell {i,a,b}, Complex.normSq (f x) :=
  residual_three d e r _ (fun x => congrArg _ (u.first x)) (fun x => congrArg _ (u.second x))

theorem mass_overlap (d : i ≠ a) (e : i ≠ b) (r : a ≠ b)
    (u : Uses (cut S i a) f) (v : Uses (cut S i b) g) :
    mass (attach i a f + attach i b g) ≤ (3/4) * (mass f + mass g) := by
  rw [mass_branch d e r u,mass_branch e d r.symm v,three_comm i a b,← mul_add,
    ← mul_assoc,mass,layer_three d e r,← sum_add_distrib,mul_sum]
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨h,t⟩ := uniform_three.mp (mem_shell.mp hx)
  norm_num
  exact overlap_word d e r u v h t

assert_kernel_only mass_pair
assert_kernel_only mass_overlap
end
end TetraStereo.Clar.Support
