import TetraStereo.Combinatorics.UniversalMolClarTorusConvex
import TetraStereo.Combinatorics.UniversalMolClarTorusTopology

/-! # Independent phases for exactly the active labels

Zero coefficients have no phase and contribute no circle. One nonzero
reference label is fixed at a positive real value. This works for every
pattern of vanishing amplitudes, including a single nonzero entry.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density)
variable {h : ℕ} {w c : Label h → ℂ}

abbrev Others (a : Active w) := {s : Active w // s ≠ a}
abbrev Variables (a : Active w) := Others a → Phase

theorem others_count (a : Active w) : Fintype.card (Others a) = count w - 1 := by
  unfold Others
  rw [Fintype.card_subtype_compl (fun s => s = a),Fintype.card_subtype_eq]

def modulus (w : Label h → ℂ) (s : Label h) : ℂ := ‖w s‖

theorem modulus_real (w : Label h → ℂ) (s : Label h) : conj (modulus w s) = modulus w s :=
  Complex.conj_ofReal _

theorem modulus_sq (w : Label h → ℂ) (s : Label h) :
    Complex.normSq (modulus w s) = Complex.normSq (w s) := by
  simp only [← Complex.sq_norm,modulus,Complex.norm_real,Real.norm_eq_abs,abs_norm]

theorem modulus_ne (s : Active w) : modulus w s.val ≠ 0 := by
  simp [modulus,s.property]

def adjust (a : Active w) (u : Variables a) (s : Label h) : ℂ :=
  if n : w s ≠ 0 then
    if e : (⟨s,n⟩ : Active w) ≠ a then (u ⟨⟨s,n⟩,e⟩).val * modulus w s else modulus w s
  else 0

theorem adjust_at (a : Active w) (u : Variables a) :
    adjust a u a.val = modulus w a.val := by
  simp [adjust,a.property]

theorem adjust_other (a : Active w) (u : Variables a) (s : Others a) :
    adjust a u s.val.val = (u s).val * modulus w s.val.val := by
  rw [adjust,dif_pos s.val.property,dif_pos s.property]

theorem adjust_moduli (a : Active w) (u : Variables a) : sameModuli w (adjust a u) := by
  intro s
  rw [adjust]
  split
  next n =>
    split
    next e => rw [map_mul,(u ⟨⟨s,n⟩,e⟩).property,one_mul,modulus_sq]
    exact modulus_sq w s
  next z => rw [not_ne_iff.mp z]

theorem adjust_injective (a : Active w) : Function.Injective (adjust a) := by
  intro u v e
  funext s
  apply Subtype.ext
  exact mul_right_cancel₀ (modulus_ne s.val)
    ((adjust_other a u s).symm.trans ((congrFun e s.val.val).trans (adjust_other a v s)))

theorem rephase (a : Active w) (m : sameModuli w c) :
    ∃ u : Variables a, density (vector (adjust a u)) = density (vector c) := by
  let z := modulus w a.val / c a.val
  have ok (s : Active w) : Complex.normSq (w s.val) ≠ 0 :=
    mt Complex.normSq_eq_zero.mp s.property
  have p : Complex.normSq z = 1 := by
    rw [show z = _ from rfl,map_div₀,modulus_sq,m _,div_self (ok a)]
  let u : Variables a := fun s => ⟨z * (c s.val.val / modulus w s.val.val),by
    rw [map_mul,p,one_mul,map_div₀,m _,modulus_sq,div_self (ok _)]⟩
  have e : adjust a u = z • c := by
    funext s
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases n : w s ≠ 0
    · by_cases k : (⟨s,n⟩ : Active w) = a
      · rw [show s = a.val from congrArg Subtype.val k,adjust_at]
        have ne : c a.val ≠ 0 := fun d => ok a
          ((m _).symm.trans (Complex.normSq_eq_zero.mpr d))
        exact (div_mul_cancel₀ _ ne).symm
      · rw [adjust_other a u ⟨⟨s,n⟩,k⟩]
        change z * (c s / modulus w s) * modulus w s = _
        rw [mul_assoc,div_mul_cancel₀ _ (modulus_ne ⟨s,n⟩)]
    have k : c s = 0 := Complex.normSq_eq_zero.mp ((m s).trans
      (Complex.normSq_eq_zero.mpr (not_ne_iff.mp n)))
    rw [adjust,dif_neg n,k,mul_zero]
  exact ⟨u,by rw [e,ray_phase c p]⟩

assert_kernel_only others_count
assert_kernel_only adjust_moduli
assert_kernel_only rephase
end
end TetraStereo.Clar.Torus
