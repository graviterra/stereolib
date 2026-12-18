import TetraStereo.Combinatorics.UniversalMolClarLoopStarWords

/-! # The overlap is exactly the strength of the star transition

The XX transition to Q is minus the ordinary overlap. Its transition
to R is identical by two-site blindness. Multiplying the XX word by
the extra local phases gives opposite signs on the two contributing
supports, so subtraction of the two amplitudes doubles the signal.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q R : Perm I} {i : I}

def overlap (P Q : Perm I) : ℝ :=
  ∑ x, if accepts Q x then Complex.normSq (Bonds.bond P x) else 0

theorem overlap_pos (P Q : Perm I) : 0 < overlap P Q := by
  refine sum_pos' (fun _ _ => ?_) ⟨anchor I,mem_univ _,?_⟩
  · split
    · exact Complex.normSq_nonneg _
    exact le_rfl
  rw [if_pos (anchor_fits _)]
  exact Complex.normSq_pos.mpr (bond_ne (anchor_fits _))

theorem overlap_form (P Q : Perm I) :
    form (Bonds.bond P) (Bonds.bond Q) eye = (overlap P Q : ℂ) := by
  rw [form_eye,overlap,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases q : accepts Q x
  · rw [if_pos q,Complex.normSq_eq_conj_mul_self]
    by_cases p : accepts P x
    · rw [bond_of p,bond_of q]
    simp [bond_off p]
  simp [q,bond_off q]

theorem bond_toggle (Q : Perm I) (i : I) (x : Bits I) :
    Bonds.bond Q (toggle Q i x) = -Bonds.bond Q x := by
  by_cases h : accepts Q x
  · rw [bond_of ((toggle_iff Q i x).mpr h),bond_of h,sign_toggle,mul_neg]
  rw [bond_off (mt (toggle_iff Q i x).mp h),bond_off h,neg_zero]

theorem xx_transition (P Q : Perm I) (i : I) :
    form (Bonds.bond P) (Bonds.bond Q) (matrix (xx Q i)) = -(overlap P Q : ℂ) := by
  rw [← overlap_form,form_eye,form_pauli]
  simp only [xx_changes,xx_value,bond_toggle,mul_one,mul_neg,sum_neg_distrib]

theorem xx_real (P Q R : Perm I) (i : I) :
    conj (cross P Q R (xx Q i)) = cross P Q R (xx Q i) := by
  simp only [cross,form_pauli,xx_value,mul_one,residual,map_sum,map_mul,map_sub,bond_real]

theorem Coincident.xx_zero (h : Coincident P Q R) (i : I) : cross P Q R (xx Q i) = 0 := by
  have e := signal_sub P Q R (u := 1) (v := -1) (by simp) (by simp) (xx Q i)
  rw [h.two (u := 1) (v := -1) (by simp) (by simp) (xx_size Q i).le,sub_self,
    map_mul,xx_real,map_sub,map_neg,map_one] at e
  have ne : (mass P Q R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos P Q R).ne'
  have z := (div_eq_zero_iff.mp e.symm).resolve_right ne
  linear_combination z / 4

theorem Coincident.xx_other (h : Coincident P Q R) (i : I) :
    form (Bonds.bond P) (Bonds.bond R) (matrix (xx Q i)) = -(overlap P Q : ℂ) := by
  have e := h.xx_zero i
  rw [cross_sub,xx_transition] at e
  exact (sub_eq_zero.mp e).symm

def factor (b : Bool) : ℂ := if b then 1 else Complex.I

theorem Fork.q_value (f : Fork P Q R i) (b : Bool) {x : Bits I}
    (p : accepts P x) (q : accepts Q (toggle Q i x)) :
    coeff (test P Q R i b) x = factor b := by
  have r : accepts R x := (f.collide _ p).mp ((toggle_iff Q i x).mp q)
  rw [f.value,p.at_site,r.at_site]
  cases b <;> cases x (.inr i) <;> simp [factor,sign]

theorem Fork.r_value (f : Fork P Q R i) (b : Bool) {x : Bits I}
    (p : accepts P x) (r : accepts R (toggle Q i x)) :
    coeff (test P Q R i b) x = -factor b := by
  rw [f.value,p.at_site,f.toggled_right r]
  cases b <;> cases x (.inr i) <;> simp [factor,sign]

theorem transition (P Q R S : Perm I) (i : I) (b : Bool) (c : ℂ)
    (h : ∀ {x}, accepts P x → accepts S (toggle Q i x) → coeff (test P Q R i b) x = c) :
    form (Bonds.bond P) (Bonds.bond S) (matrix (test P Q R i b)) =
      c * form (Bonds.bond P) (Bonds.bond S) (matrix (xx Q i)) := by
  rw [form_pauli,form_pauli]
  simp only [changes,xx_changes,xx_value,mul_one,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases p : accepts P x
  · by_cases s : accepts S (toggle Q i x)
    · rw [h p s,mul_comm _ c]
    simp [bond_off s]
  simp [bond_off p]

theorem Fork.cross_eq (f : Fork P Q R i) (b : Bool) :
    cross P Q R (test P Q R i b) = -2 * (overlap P Q : ℂ) * factor b := by
  rw [cross_sub,transition P Q R Q i b _ (f.q_value b),transition P Q R R i b _ (f.r_value b),
    xx_transition,f.collide.xx_other]
  ring

assert_kernel_only overlap_pos
assert_kernel_only overlap_form
assert_kernel_only Coincident.xx_zero
assert_kernel_only Fork.cross_eq
end
end TetraStereo.Clar.Star
