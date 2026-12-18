import TetraStereo.Combinatorics.UniversalMolClarLoopStarMasks

/-! # All-or-nothing Pauli sensitivity

The bound on the slope is attained by every nonconstant Pauli
reading. The active words have a character that is constant on the
common unshifted support and takes opposite values on the two
shifted supports. Every other word is blind.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {P Q R : Perm I} {w : Quantum.Word (Sites I)} {u v : ℂ}

def Active (P Q R : Perm I) (w : Quantum.Word (Sites I)) :=
  TrivialChar P Q w ∧ ∃ a b, accepts P a ∧ accepts Q (flipWord w a) ∧
    accepts P b ∧ accepts R (flipWord w b) ∧ coeff w a ≠ coeff w b

variable [DecidableEq I]

theorem no_transition (h : ¬Connected P Q w) :
    form (Bonds.bond P) (Bonds.bond Q) (matrix w) = 0 := by
  rw [form_pauli]
  refine sum_eq_zero fun x _ => ?_
  by_cases p : accepts P x
  · simp [bond_off (show ¬accepts Q (flipWord w x) from fun q => h ⟨x,p,q⟩)]
  simp [bond_off p]

theorem TrivialChar.transition (h : TrivialChar P Q w) {a : Bits I} (p : accepts P a)
    (q : accepts Q (flipWord w a)) :
    form (Bonds.bond P) (Bonds.bond Q) (matrix w) = bare P Q w * coeff w a := by
  rw [form_pauli,bare,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases s : accepts P x
  · by_cases t : accepts Q (flipWord w x)
    · rw [h.const p q s t]
    simp [bond_off t]
  simp [bond_off s]

theorem Coincident.cross_value (h : Coincident P Q R) (c : TrivialChar P Q w)
    {a b : Bits I} (p : accepts P a) (q : accepts Q (flipWord w a)) (s : accepts P b)
    (r : accepts R (flipWord w b)) :
    cross P Q R w = bare P Q w * (coeff w a - coeff w b) := by
  rw [cross_sub,c.transition p q,((h.character_iff w).mp c).transition s r,← h.bare_eq,mul_sub]

theorem Coincident.inactive (h : Coincident P Q R) (n : ¬Active P Q R w) :
    cross P Q R w = 0 := by
  by_cases c : TrivialChar P Q w
  · by_cases k : Connected P Q w
    · have l := (h.connected_iff w).mp k
      obtain ⟨a,p,q⟩ := k
      obtain ⟨b,s,r⟩ := l
      have e : coeff w a = coeff w b := by_contra fun ne => n ⟨c,a,b,p,q,s,r,ne⟩
      rw [h.cross_value c p q s r,e,sub_self,mul_zero]
    rw [cross_sub,no_transition k,no_transition (mt (h.connected_iff w).mpr k),sub_self]
  rw [cross_sub,character_zero c,character_zero (mt (h.character_iff w).mpr c),sub_self]

theorem Coincident.active (h : Coincident P Q R) (a : Active P Q R w) :
    ‖cross P Q R w‖ = 2 * overlap P Q := by
  obtain ⟨c,x,y,p,q,s,r,ne⟩ := a
  have k : Connected P Q w := ⟨x,p,q⟩
  have e := (coeff_pm w x y).resolve_left ne
  rw [h.cross_value c p q s r,e,show -coeff w y - coeff w y = -2 * coeff w y by ring,
    norm_mul,k.bare_norm,norm_mul,norm_neg,Complex.norm_ofNat,coeff_norm,mul_one,mul_comm]

theorem Coincident.quantized (h : Coincident P Q R) (w : Quantum.Word (Sites I)) :
    gain P Q R w = if Active P Q R w then slope P Q R else 0 := by
  split
  · rename_i a
    rw [gain,h.active a,slope]
    ring
  · rename_i n
    rw [gain,h.inactive n,norm_zero,mul_zero,zero_div]

theorem Coincident.active_iff (h : Coincident P Q R) (w : Quantum.Word (Sites I)) :
    Active P Q R w ↔ gain P Q R w = slope P Q R := by
  rw [h.quantized]
  split
  · simp_all
  · simp_all [(slope_pos P Q R).ne]

theorem Coincident.gap_formula (h : Coincident P Q R) (hu : u * conj u = 1) (hv : v * conj v = 1)
    (w : Quantum.Word (Sites I)) :
    gap P Q R u v w =
      if Active P Q R w then slope P Q R *
        (if Even (occurs Y w) then |u.re - v.re| else |u.im - v.im|) else 0 := by
  rcases Nat.even_or_odd (occurs Y w) with a|a
  · rw [even_gap P Q R hu hv a,h.quantized,if_pos a]
    split <;> simp
  rw [odd_gap P Q R hu hv a,h.quantized,if_neg (Nat.not_even_iff_odd.mpr a)]
  split <;> simp

theorem Fork.binary_gap (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1)
    (w : Quantum.Word (Sites I)) :
    gap P Q R u v w = 0 ∨ gap P Q R u v w =
      gap P Q R u v (test P Q R i (decide (Even (occurs Y w)))) := by
  rw [f.collide.gap_formula hu hv]
  by_cases a : Active P Q R w
  · rw [if_pos a]
    right
    split
    · rename_i e
      rw [decide_eq_true e,f.xxzz_gap hu hv]
    · rename_i e
      rw [decide_eq_false e,f.xyz_gap hu hv]
  exact .inl (if_neg a)

assert_kernel_only Coincident.active_iff
assert_kernel_only Coincident.quantized
assert_kernel_only Coincident.gap_formula
assert_kernel_only Fork.binary_gap
end
end TetraStereo.Clar.Star
