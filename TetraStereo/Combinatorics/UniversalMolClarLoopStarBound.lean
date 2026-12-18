import TetraStereo.Combinatorics.UniversalMolClarLoopStarProfile

/-! # A uniform transition bound over every Pauli word

The common support after arbitrary bit flips is either empty or an
affine translate of the common support before the flips. Every Pauli
matrix contributes phases of modulus one there. The ordinary positive
singlet overlap therefore bounds every Pauli transition in modulus.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {P Q R : Perm I} {a x : Bits I}

def shift (a : Bits I) : Perm (Bits I) where
  toFun x j := (x j ^^ a j) ^^ anchor I j
  invFun x j := (x j ^^ a j) ^^ anchor I j
  left_inv x := by
    funext j
    change ((((x j ^^ a j) ^^ anchor I j) ^^ a j) ^^ anchor I j) = x j
    cases x j <;> cases a j <;> cases anchor I j <;> rfl
  right_inv x := by
    funext j
    change ((((x j ^^ a j) ^^ anchor I j) ^^ a j) ^^ anchor I j) = x j
    cases x j <;> cases a j <;> cases anchor I j <;> rfl

private theorem shift_bit : ∀ (s t : Letter) (l r j k : Bool),
    action s l = !(action t r) →
    ((j ^^ l) = (k ^^ r) ↔ action s j = !(action t k)) := by decide +kernel

theorem shift_after {w : Quantum.Word (Sites I)} (h : accepts Q (flipWord w a)) (x : Bits I) :
    accepts Q (shift a x) ↔ accepts Q (flipWord w x) := by
  unfold accepts fits
  refine forall_congr' fun i => ?_
  simp only [shift,Equiv.coe_fn_mk,flipped,anchor,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
    Bool.xor_false,Bool.xor_true,Bool.not_not]
  exact shift_bit (w (.inl (Q i))) (w (.inr i)) _ _ _ _ (h.at_site i)

theorem shift_before (h : accepts P a) (x : Bits I) :
    accepts P (shift a x) ↔ accepts P x :=
  shift_after (w := fun _ => one) h x

variable [Fintype I]

theorem coeff_norm (w : Quantum.Word (Sites I)) (x : Bits I) : ‖coeff w x‖ = 1 := by
  rw [coeff,norm_prod]
  apply prod_eq_one
  intro j _
  cases w j <;> cases x j <;> simp [Quantum.phase,Inertia.entry,Quantum.action,sign]

theorem bond_norm_of (h : accepts P x) : ‖Bonds.bond P x‖ = ‖d I‖ := by
  rw [bond_of h,norm_mul,Complex.norm_def (signed x),sign_sq,Real.sqrt_one,mul_one]

theorem term_norm {w : Quantum.Word (Sites I)} (p : accepts P a) (q : accepts Q (flipWord w a))
    (x : Bits I) :
    ‖conj (Bonds.bond P x) * Bonds.bond Q (flipWord w x) * coeff w x‖ =
      if accepts Q (shift a x) then Complex.normSq (Bonds.bond P (shift a x)) else 0 := by
  rw [norm_mul,coeff_norm,mul_one,norm_mul,Complex.norm_conj]
  by_cases t : accepts Q (flipWord w x)
  · rw [if_pos ((shift_after q x).mpr t),Complex.normSq_eq_norm_sq]
    by_cases s : accepts P x
    · rw [bond_norm_of s,bond_norm_of t,bond_norm_of ((shift_before p x).mpr s),sq]
    rw [bond_off s,bond_off (mt (shift_before p x).mp s)]
    simp
  rw [if_neg (mt (shift_after q x).mp t),bond_off t,norm_zero,mul_zero]

variable [DecidableEq I]

theorem bound (P Q : Perm I) (w : Quantum.Word (Sites I)) :
    ‖form (Bonds.bond P) (Bonds.bond Q) (matrix w)‖ ≤ overlap P Q := by
  rw [form_pauli]
  by_cases h : ∃ a, accepts P a ∧ accepts Q (flipWord w a)
  · obtain ⟨a,p,q⟩ := h
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    unfold overlap
    conv_rhs => rw [← Equiv.sum_comp (shift a)]
    exact sum_congr rfl fun x _ => term_norm p q x
  have z (x : Bits I) : conj (Bonds.bond P x) * Bonds.bond Q (flipWord w x) = 0 := by
    by_cases p : accepts P x
    · exact mul_eq_zero_of_right _ (bond_off (fun q => h ⟨x,p,q⟩))
    simp [bond_off p]
  simp only [z,zero_mul,sum_const_zero,norm_zero]
  exact (overlap_pos P Q).le

theorem Coincident.overlap_eq (h : Coincident P Q R) : overlap P Q = overlap P R := by
  unfold overlap
  refine sum_congr rfl fun x _ => ?_
  by_cases p : accepts P x
  · simp only [accepts,h _ p]
  simp [bond_off p]

theorem Coincident.cross_bound (h : Coincident P Q R) (w : Quantum.Word (Sites I)) :
    ‖cross P Q R w‖ ≤ 2 * overlap P Q := by
  rw [cross_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (bound P Q w) ((bound P R w).trans_eq h.overlap_eq.symm))

assert_kernel_only bound
assert_kernel_only Coincident.cross_bound
end
end TetraStereo.Clar.Star
