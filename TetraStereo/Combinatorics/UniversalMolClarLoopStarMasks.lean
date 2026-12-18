import TetraStereo.Combinatorics.UniversalMolClarLoopStarCharacters

/-! # Removing the Pauli phases

Replacing Y by X and Z by identity keeps the flip pattern.
The resulting transition is either zero or the ordinary overlap
times one sign. For coincident columns it is identical for Q and R
by common-axis blindness, at every weight.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {P Q R : Perm I} {w : Quantum.Word (Sites I)}

def mask (w : Quantum.Word (Sites I)) : Quantum.Word (Sites I) :=
  fun j => if w j = X ∨ w j = Y then X else one

theorem mask_letters (w : Quantum.Word (Sites I)) (j : Sites I) :
    mask w j = one ∨ mask w j = X := by unfold mask;split <;> simp

theorem mask_flip (w : Quantum.Word (Sites I)) (x : Bits I) :
    flipWord (mask w) x = flipWord w x := by
  funext j
  simp only [flipWord,mask]
  cases w j <;> simp [action]

variable [Fintype I]

theorem mask_coeff (w : Quantum.Word (Sites I)) (x : Bits I) :
    coeff (mask w) x = 1 := by
  apply prod_eq_one
  intro j _
  rcases mask_letters w j with e|e <;> simp [e,Quantum.phase,Inertia.entry,action]

variable [DecidableEq I]

def bare (P Q : Perm I) (w : Quantum.Word (Sites I)) :=
  ∑ x, conj (Bonds.bond P x) * Bonds.bond Q (flipWord w x)

theorem mask_eq (P Q : Perm I) (w : Quantum.Word (Sites I)) :
    form (Bonds.bond P) (Bonds.bond Q) (matrix (mask w)) = bare P Q w := by
  rw [form_pauli]
  simp only [mask_coeff,mask_flip,mul_one,bare]

theorem bare_real (P Q : Perm I) (w : Quantum.Word (Sites I)) :
    conj (bare P Q w) = bare P Q w := by simp only [bare,map_sum,map_mul,bond_real]

theorem Coincident.bare_eq (h : Coincident P Q R) (w : Quantum.Word (Sites I)) :
    bare P Q w = bare P R w := by
  have e := signal_sub P Q R (u := 1) (v := -1) (by simp) (by simp) (mask w)
  have same : signal P Q R 1 (mask w) = signal P Q R (-1) (mask w) :=
    from_same (invariant P Q R _) (invariant P Q R _)
      (h.same_z (by simp) (by simp)) X (mask_letters w)
  rw [same,sub_self,cross_sub,mask_eq,mask_eq,map_mul,map_sub,map_sub,map_neg,map_one,
    bare_real,bare_real] at e
  have ne : (mass P Q R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos P Q R).ne'
  have z := (div_eq_zero_iff.mp e.symm).resolve_right ne
  linear_combination z / 4

theorem bare_zero (h : ¬Connected P Q w) : bare P Q w = 0 := by
  refine sum_eq_zero fun x _ => ?_
  by_cases p : accepts P x
  · exact mul_eq_zero_of_right _ (bond_off (fun q => h ⟨x,p,q⟩))
  simp [bond_off p]

theorem Connected.bare_formula (h : Connected P Q w) :
    bare P Q w = (overlap P Q : ℂ) * signed (flipWord w (anchor I)) := by
  obtain ⟨a,p,q⟩ := h
  rw [bare,← overlap_form,form_eye,sum_mul]
  conv_rhs => rw [← Equiv.sum_comp (shift a)]
  refine sum_congr rfl fun x _ => ?_
  by_cases s : accepts P x
  · by_cases t : accepts Q (flipWord w x)
    · rw [bond_of s,bond_of t,bond_of ((shift_before p x).mpr s),
        bond_of ((shift_after q x).mpr t),sign_word,map_mul,map_mul]
      calc
        _ = (conj (d I) * d I) * (conj (signed x) * signed x) *
              signed (flipWord w (anchor I)) := by ring
        _ = _ := by rw [sign_unit,mul_mul_mul_comm (conj (d I)) _ (d I),sign_unit]
    simp [bond_off t,bond_off (mt (shift_after q x).mp t)]
  simp [bond_off s,bond_off (mt (shift_before p x).mp s)]

theorem Connected.bare_norm (h : Connected P Q w) : ‖bare P Q w‖ = overlap P Q := by
  rw [h.bare_formula,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (overlap_pos P Q),
    Complex.norm_def,sign_sq,Real.sqrt_one,mul_one]

theorem Coincident.connected_iff (h : Coincident P Q R) (w : Quantum.Word (Sites I)) :
    Connected P Q w ↔ Connected P R w := by
  have e := h.bare_eq w
  constructor
  · intro a
    by_contra b
    have m := a.bare_norm
    rw [e,bare_zero b,norm_zero] at m
    exact (overlap_pos P Q).ne m
  · intro b
    by_contra a
    have m := b.bare_norm
    rw [← e,bare_zero a,norm_zero] at m
    exact (overlap_pos P R).ne m

omit [DecidableEq I] in
theorem Coincident.character_iff (h : Coincident P Q R) (w : Quantum.Word (Sites I)) :
    TrivialChar P Q w ↔ TrivialChar P R w := by
  exact ⟨fun a x p r => a x p ((h _ p).mpr r),
    fun a x p q => a x p ((h _ p).mp q)⟩

assert_kernel_only Coincident.bare_eq
assert_kernel_only Connected.bare_norm
assert_kernel_only Coincident.connected_iff
end
end TetraStereo.Clar.Star
