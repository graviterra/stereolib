import TetraStereo.Combinatorics.UniversalMolClarLoopStarMass

/-! # Pauli characters and affine overlap supports

For each flip pattern the two dimer amplitudes have a fixed relative
sign. Shifting by a common configuration preserves their product,
and multiplies the Pauli coefficient by a constant sign. A nontrivial
character therefore makes the entire transition vanish.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {P Q R : Perm I} {a x : Bits I} {w : Quantum.Word (Sites I)}

def Connected (P Q : Perm I) (w : Quantum.Word (Sites I)) :=
  ∃ x, accepts P x ∧ accepts Q (flipWord w x)

theorem shift_commutes (w : Quantum.Word (Sites I)) (a x : Bits I) :
    flipWord w (shift a x) = shift a (flipWord w x) := by
  funext j
  simp only [flipWord,shift,Equiv.coe_fn_mk]
  cases w j <;> cases x j <;> cases a j <;> cases anchor I j <;> rfl

variable [Fintype I]

def TrivialChar (P Q : Perm I) (w : Quantum.Word (Sites I)) :=
  ∀ x, accepts P x → accepts Q x → coeff w x = coeff w (anchor I)

theorem coeff_shift (w : Quantum.Word (Sites I)) (a x : Bits I) :
    coeff w (shift a x) * coeff w (anchor I) = coeff w x * coeff w a := by
  simp only [coeff,← prod_mul_distrib,shift,Equiv.coe_fn_mk]
  refine prod_congr rfl fun j _ => ?_
  cases w j <;> cases x j <;> cases a j <;> cases anchor I j <;>
    simp [Quantum.phase,Inertia.entry,Quantum.action,sign]

theorem coeff_ne (w : Quantum.Word (Sites I)) (x : Bits I) : coeff w x ≠ 0 := by
  intro h
  have e := coeff_norm w x
  rw [h,norm_zero] at e
  exact zero_ne_one e

theorem coeff_pm (w : Quantum.Word (Sites I)) (x a : Bits I) :
    coeff w x = coeff w a ∨ coeff w x = -coeff w a := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [sq,sq,coeff,coeff,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  cases w j <;> cases x j <;> cases a j <;> simp [Quantum.phase,Inertia.entry,Quantum.action,sign]

theorem TrivialChar.const (h : TrivialChar P Q w)
    (p : accepts P a) (q : accepts Q (flipWord w a))
    (s : accepts P x) (t : accepts Q (flipWord w x)) : coeff w x = coeff w a := by
  have e := coeff_shift w a x
  rw [h _ ((shift_before p x).mpr s) ((shift_after q x).mpr t)] at e
  have m := coeff_shift w a a
  rw [h _ ((shift_before p a).mpr p) ((shift_after q a).mpr q)] at m
  exact mul_right_cancel₀ (coeff_ne w a) (e.symm.trans m)

theorem sign_shift (a x : Bits I) : signed (shift a x) = signed x * signed a := by
  rw [signed,signed,signed,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [shift,Equiv.coe_fn_mk,anchor,Sum.elim_inl]
  have k (l r : Bool) : (if (l ^^ r ^^ false) then (-1:ℂ) else 1) =
      (if l then -1 else 1) * (if r then -1 else 1) := by cases l <;> cases r <;> simp
  exact k _ _

theorem sign_word (w : Quantum.Word (Sites I)) (x : Bits I) :
    signed (flipWord w x) = signed x * signed (flipWord w (anchor I)) := by
  rw [signed,signed,signed,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [flipWord,anchor,Sum.elim_inl]
  have k (s : Letter) (l : Bool) : (if action s l then (-1:ℂ) else 1) =
      (if l then -1 else 1) * (if action s false then -1 else 1) := by
    cases s <;> cases l <;> simp [action]
  exact k _ _

theorem bond_shift (p : accepts P a) (x : Bits I) :
    Bonds.bond P (shift a x) = Bonds.bond P x * signed a := by
  by_cases h : accepts P x
  · rw [bond_of ((shift_before p x).mpr h),bond_of h,sign_shift,mul_assoc]
  rw [bond_off (mt (shift_before p x).mp h),bond_off h,zero_mul]

variable [DecidableEq I]

theorem character_zero (h : ¬TrivialChar P Q w) :
    form (Bonds.bond P) (Bonds.bond Q) (matrix w) = 0 := by
  unfold TrivialChar at h
  push Not at h
  obtain ⟨a,p,q,ne⟩ := h
  let c := form (Bonds.bond P) (Bonds.bond Q) (matrix w)
  have e : c * coeff w (anchor I) = c * coeff w a := by
    unfold c
    rw [form_pauli]
    conv_lhs => rw [← Equiv.sum_comp (shift a)]
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [shift_commutes,bond_shift p,bond_shift q,map_mul,mul_mul_mul_comm,sign_unit,mul_one,
      mul_assoc,coeff_shift]
    ring
  exact by_contra fun n => ne (mul_left_cancel₀ n e).symm

assert_kernel_only TrivialChar.const
assert_kernel_only character_zero
end
end TetraStereo.Clar.Star
