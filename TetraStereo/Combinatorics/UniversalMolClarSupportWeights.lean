import TetraStereo.Combinatorics.UniversalMolClarSupportProjection

/-! # Squared masses and orthogonality

The ambient sum runs over all words, including spectators. Its uniform
multiplicity will cancel between the error bound and its input data.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} {S K : Finset V} {i a : V} {E : V → V → Prop}
  {f g y : Spin V → ℂ} {x : Spin V}

def mark (E : V → V → Prop) (S : Finset V) (f : Spin V → ℂ) (x : Spin V) :=
  if Admissible E S x then 0 else Complex.normSq (f x)

theorem mark_nonneg (E : V → V → Prop) (S : Finset V) (f : Spin V → ℂ) (x : Spin V) :
    0 ≤ mark E S f x := by
  unfold mark
  split
  · exact le_rfl
  · exact Complex.normSq_nonneg _

theorem mark_absent (hi : i ∈ S) (m : ∀ j ∈ neighbours E S i, x i = x j)
    (f : Spin V → ℂ) : mark E S f x = Complex.normSq (f x) := by
  apply if_neg
  rintro ⟨p,h,t⟩
  obtain ⟨b,l,_⟩ := h i hi
  exact t i hi (m _ (mem_neighbours.mpr ⟨b,l⟩))

theorem norm_sign (u : Bool) : Complex.normSq (parity u) = 1 := by
  cases u <;> simp [parity]

theorem bracket_swap (u v : Bool) : bracket v u = -bracket u v := by
  cases u <;> cases v <;> simp [bracket,parity]

variable [DecidableEq V]

theorem Uses.swap (h : Uses (cut S i a) f) (x : Spin V) :
    f (x ∘ Equiv.swap i a) = f x := by
  apply h
  exact fun _ m => congrArg x (Equiv.swap_apply_of_ne_of_ne
    (mem_cut.mp m).2.1 (mem_cut.mp m).1)

theorem swap_attach (h : Uses (cut S i a) f) (x : Spin V) :
    attach i a f (x ∘ Equiv.swap i a) = -attach i a f x := by
  rw [attach,h.swap,Function.comp_apply,Function.comp_apply,
    Equiv.swap_apply_left,Equiv.swap_apply_right,bracket_swap,neg_mul,attach]

variable [Fintype V]

def mass (f : Spin V → ℂ) := ∑ x, Complex.normSq (f x)
def loss (E : V → V → Prop) (S : Finset V) (f : Spin V → ℂ) := ∑ x, mark E S f x
def pairing (f g : Spin V → ℂ) := ∑ x, f x * conj (g x)
def shell (K : Finset V) := univ.filter (Uniform K)

theorem mass_nonneg (f : Spin V → ℂ) : 0 ≤ mass f :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem loss_nonneg (E : V → V → Prop) (S : Finset V) (f : Spin V → ℂ) :
    0 ≤ loss E S f := sum_nonneg fun _ _ => mark_nonneg _ _ _ _

theorem mem_shell : x ∈ shell K ↔ Uniform K x := by simp [shell]

theorem real_flip (i : V) (p : Spin V → ℝ) :
    ∑ x, p (flipAt i x) = ∑ x, p x := Equiv.sum_comp (flipEquiv i) p

theorem pair_self (f : Spin V → ℂ) : pairing f f = (mass f : ℂ) := by
  simp only [pairing,mass,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,mul_comm]

theorem pair_add (f g y : Spin V → ℂ) : pairing (f+g) y = pairing f y + pairing g y := by
  simp [pairing,add_mul,sum_add_distrib]

theorem mass_orthogonal (h : pairing f g = 0) : mass (f+g) = mass f + mass g := by
  simp only [mass,Pi.add_apply,Complex.normSq_add,sum_add_distrib,← mul_sum,
    ← Complex.re_sum]
  rw [show (∑ x, f x * conj (g x)) = 0 from h]
  simp

theorem Symmetric.orthogonal (s : Symmetric K y) (hi : i ∈ K) (ha : a ∈ K)
    (h : Uses (cut S i a) f) : pairing (attach i a f) y = 0 := by
  let e : Equiv.Perm (Spin V) := (Equiv.swap i a).symm.arrowCongr (Equiv.refl Bool)
  have l : pairing (attach i a f) y = -pairing (attach i a f) y := by
    unfold pairing
    conv_lhs => rw [← Equiv.sum_comp e (fun x => attach i a f x * conj (y x))]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    change attach i a f (x ∘ Equiv.swap i a) * conj (y (x ∘ Equiv.swap i a)) = _
    rw [s i hi a ha,swap_attach h,neg_mul]
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp l)

theorem shell_bound (hi : i ∈ S) (m : i ∈ K) (h : neighbours E S i ⊆ K)
    (f : Spin V → ℂ) : ∑ x ∈ shell K, Complex.normSq (f x) ≤ loss E S f := by
  calc
    _ = ∑ x ∈ shell K, mark E S f x :=
      sum_congr rfl fun _ hx => (mark_absent hi (fun j hj =>
        mem_shell.mp hx i m j (h hj)) f).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mark_nonneg _ _ _ _)

assert_kernel_only Symmetric.orthogonal
assert_kernel_only mass_orthogonal
assert_kernel_only shell_bound
end
end TetraStereo.Clar.Support
