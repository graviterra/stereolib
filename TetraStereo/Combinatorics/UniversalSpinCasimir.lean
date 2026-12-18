import TetraStereo.Combinatorics.UniversalSpinJoint
import Mathlib.Tactic.Module

/-!
# Spin one half from the binary basis

The local operators here act as half the three Pauli matrices in the
product basis, with false for up and true for down. In particular
the total-spin operator is defined by squaring the three component sums.
Its exchange expansion is derived from their actions, including every
diagonal term. No spin or exchange identity is an input.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.HalfSpin
open Module Equiv LinearMap

variable {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [DecidableEq I]
  (B : Basis (I → Bool) ℂ V)

def flipSite (i : I) (x : I → Bool) : I → Bool :=
  fun k => if k = i then !(x k) else x k

def zValue (i : I) (x : I → Bool) : ℂ := if x i then -(1/2) else 1/2

def Sx (i : I) : Module.End ℂ V :=
  B.constr ℂ fun x => (1/2 : ℂ) • B (flipSite i x)

def Sy (i : I) : Module.End ℂ V :=
  Complex.I • (B.constr ℂ fun x => zValue i x • B (flipSite i x))

def Sz (i : I) : Module.End ℂ V :=
  B.constr ℂ fun x => zValue i x • B x

/-- Isotropic pair operator, defined also on the diagonal. -/
def pair (i j : I) : Module.End ℂ V :=
  Sx B i * Sx B j + Sy B i * Sy B j + Sz B i * Sz B j

theorem pair_apply (i j : I) (x : I → Bool) :
    pair B i j (B x) =
      (1/2 : ℂ) • (1/2 : ℂ) • B (flipSite i (flipSite j x)) -
      zValue j x • zValue i (flipSite j x) • B (flipSite i (flipSite j x)) +
      zValue j x • zValue i x • B x := by
  rw [pair, Sy, Sy, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
    neg_one_smul, ← sub_eq_add_neg]
  simp only [Sx, Sz, add_apply, sub_apply, Module.End.mul_apply, Basis.constr_basis, map_smul]

theorem pair_self (i : I) : pair B i i = (3/4 : ℂ) • 1 := by
  apply B.ext
  intro x
  have inv : flipSite i (flipSite i x) = x := by
    funext k
    by_cases e : k = i <;> simp [flipSite, e]
  rw [pair_apply, inv, smul_apply, Module.End.one_apply]
  cases e : x i <;> simp [zValue, flipSite, e] <;> module

private theorem swap_sites {i j : I} (hne : i ≠ j) (x : I → Bool) :
    x ∘ (swap i j : Perm I) =
      if x i = x j then x else flipSite i (flipSite j x) := by
  funext k
  by_cases e : k = i
  · subst k
    cases hi : x i <;> cases hj : x j <;> simp [hi, hj, flipSite, hne]
  by_cases f : k = j
  · subst k
    cases hi : x i <;> cases hj : x j <;> simp [hi, hj, flipSite, hne.symm]
  split <;> simp [flipSite, swap_apply_def, e, f]

variable (ρ : Perm I →* Module.End ℂ V)
  (act : ∀ g x, ρ g (B x) = B (x ∘ (g⁻¹ : Perm I)))

include act in
theorem pair_eq {i j : I} (h : i ≠ j) :
    pair B i j = (1/2 : ℂ) • ρ (swap i j) - (1/4 : ℂ) • 1 := by
  apply B.ext
  intro x
  rw [pair_apply, sub_apply, smul_apply, smul_apply, Module.End.one_apply, act,
    Equiv.swap_inv, swap_sites h]
  cases hi : x i <;> cases hj : x j <;> simp [zValue, hi, hj, flipSite, h] <;> module

variable [Fintype I]

/-- Total spin squared at ħ = 1. -/
def casimir : Module.End ℂ V :=
  (∑ i, Sx B i) ^ 2 + (∑ i, Sy B i) ^ 2 + (∑ i, Sz B i) ^ 2

/-- Ordered pairs, so an undirected bond enters at one orientation or
with coefficients adding to its desired exchange strength. -/
def exchange (J : I → I → ℂ) : Module.End ℂ V :=
  ∑ i, ∑ j, J i j • pair B i j

theorem casimir_eq : casimir B = exchange B (fun _ _ => 1) := by
  simp only [casimir, exchange, pair, sq, one_smul, Finset.sum_mul, Finset.sum_add_distrib]
  simp only [Finset.mul_sum]

/-- One copy supplies the swap terms and one the scalar terms. -/
abbrev Term (I : Type) := (I × I) ⊕ (I × I)

def word : Term I → Perm I
  | .inl (i,j) => swap i j
  | .inr _ => 1

def exchangeWeight (J : I → I → ℂ) : Term I → ℂ
  | .inl (i,j) => J i j * (1/2)
  | .inr (i,j) => J i j * (if i = j then 1/4 else -(1/4))

def weight : Term I → ℂ := exchangeWeight fun _ _ => 1

include act in
theorem exchange_sum (J : I → I → ℂ) :
    exchange B J = ∑ k, exchangeWeight J k • ρ (word k) := by
  rw [exchange, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    have same : swap i i = (1 : Perm I) := swap_self i
    simp only [exchangeWeight, word, same, map_one, if_true, pair_self]
    module
  simp only [exchangeWeight, word, map_one, if_neg h, pair_eq B ρ act h]
  module

include act in
theorem casimir_sum :
    casimir B = ∑ k, weight k • ρ (word k) := by
  rw [casimir_eq, exchange_sum B ρ act]
  rfl

include act in
omit [Fintype I] in
theorem pair_covariant (g : Perm I) (i j : I) :
    ρ g * pair B i j = pair B (g i) (g j) * ρ g := by
  by_cases h : i = j
  · subst j
    rw [pair_self, pair_self, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [pair_eq B ρ act h, pair_eq B ρ act (g.injective.ne h), mul_sub, sub_mul,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one, one_mul,
    ← map_mul, mul_swap_eq_swap_mul, map_mul]

include act in
/-- Any simultaneous relabeling that preserves the ordered coefficients
is a symmetry of the exchange operator. -/
theorem exchange_invariant (J : I → I → ℂ) (g : Perm I)
    (inv : ∀ i j, J (g i) (g j) = J i j) :
    Commute (ρ g) (exchange B J) := by
  change ρ g * exchange B J = exchange B J * ρ g
  rw [exchange, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv g _ _ fun i => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv g _ _ fun j => ?_
  rw [inv, mul_smul_comm, smul_mul_assoc, pair_covariant B ρ act]

include act in
theorem casimir_commute (g : Perm I) : Commute (ρ g) (casimir B) := by
  rw [casimir_eq]
  exact exchange_invariant B ρ act _ g (fun _ _ => rfl)

include act in
theorem exchange_commute (J : I → I → ℂ) :
    Commute (exchange B J) (casimir B) := by
  rw [exchange_sum B ρ act]
  apply Commute.sum_left
  intro k _
  exact (casimir_commute B ρ act (word k)).smul_left _

include act in
omit [DecidableEq I] in
/-- Permuting configurations in the standard orthonormal spin basis
automatically preserves the inner product. -/
theorem basis_unitary (hB : Orthonormal ℂ B) : SpinCharacter.Preserves ρ := by
  classical
  intro g x y
  have basis_pair (a b : I → Bool) :
      inner ℂ (ρ g (B a)) (ρ g (B b)) = inner ℂ (B a) (B b) := by
    have inj : Function.Injective (fun x : I → Bool => x ∘ (g⁻¹ : Perm I)) := by
      intro v w h
      funext i
      simpa [Function.comp] using congrFun h (g i)
    rw [act, act, orthonormal_iff_ite.mp hB, orthonormal_iff_ite.mp hB]
    exact if_congr (inj.eq_iff) rfl rfl
  rw [← B.sum_repr x, ← B.sum_repr y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    basis_pair]

assert_kernel_only basis_unitary

variable (unitary : SpinCharacter.Preserves ρ)

include act unitary in
omit [Fintype I] in
theorem pair_hermitian (i j : I) : (pair B i j).IsSymmetric := by
  have hid : (1 : Module.End ℂ V).IsSymmetric := fun _ _ => rfl
  by_cases h : i = j
  · subst j
    rw [pair_self]
    exact hid.smul (by simp [map_ofNat])
  have hs : (ρ (swap i j)).IsSymmetric := by
    intro x y
    have inv : ρ (swap i j) (ρ (swap i j) y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, swap_mul_self, map_one, Module.End.one_apply]
    simpa only [inv] using unitary (swap i j) x (ρ (swap i j) y)
  rw [pair_eq B ρ act h]
  exact (hs.smul (by simp [map_ofNat])).sub (hid.smul (by simp [map_ofNat]))

include act unitary in
/-- Real coefficients, with no sign or connectivity restriction. -/
theorem exchange_hermitian (J : I → I → ℝ) :
    (exchange B fun i j => (J i j : ℂ)).IsSymmetric := by
  unfold exchange
  apply isSymmetric_sum
  intro i _
  apply isSymmetric_sum
  intro j _
  exact (pair_hermitian B ρ act unitary i j).smul (by simp)

include act unitary in
theorem casimir_hermitian : (casimir B).IsSymmetric := by
  rw [casimir_eq]
  simpa only [Complex.ofReal_one] using exchange_hermitian B ρ act unitary (fun _ _ => 1)

assert_kernel_only pair_covariant
assert_kernel_only exchange_invariant
assert_kernel_only casimir_commute
assert_kernel_only exchange_commute
assert_kernel_only pair_hermitian
assert_kernel_only exchange_hermitian
assert_kernel_only casimir_hermitian
assert_kernel_only pair_self
assert_kernel_only pair_eq
assert_kernel_only casimir_eq
assert_kernel_only exchange_sum
assert_kernel_only casimir_sum

end TetraStereo.Combinatorics.SpinReturn.HalfSpin
