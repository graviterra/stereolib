import TetraStereo.Gaussian.HatArithmeticSections
import TetraStereo.Gaussian.HatArithmeticChoices

/-!
# Graviterra — the exact number of coefficient fields in the Gaussian center

There are 2^continuum different maximal subfields containing the full
ordinary dyadic action. Every one maps bijectively to the same residue
field. A fixed nonzero square-zero scalar already allows the lower bound.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Function Cardinal IsLocalRing Coefficient Coding
open scoped Cardinal

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

include d hn in
theorem center_bound : #(Center S) ≤ 𝔠 := by
  choose j a hj ha using ratio d hn
  let code (x : Center S) : (ℕ → ℕ) × (ℕ → ℤ) := (j x,a x)
  have hi : Injective code := by
    intro x y h
    have e : j x = j y := congrArg Prod.fst h
    have t : a x = a y := congrArg Prod.snd h
    apply (denominator d (hj x)).mul_left_cancel
    rw [ha,e,ha,t]
  apply (mk_le_of_injective hi).trans_eq
  simp only [mk_prod,mk_arrow,mk_nat,mk_int,lift_id,aleph0_power_aleph0,continuum_mul_self]

variable [IsLocalRing (Center S)]

include d hn in
theorem perturbation : ∃ e : Center S, e ≠ 0 ∧ e^2 = 0 ∧ IsLocalRing.residue (Center S) e = 0 := by
  obtain ⟨e,he⟩ := full_interval d hn (1/2) (by norm_num) (by norm_num)
  have h₀ : e ≠ 0 := by rw [Ne, ← (valuation d hn).zero, he]; norm_num
  have h₂ : e^2 = 0 := by rw [(valuation d hn).threshold,he]; norm_num
  exact ⟨e,h₀,h₂,((valuation d hn).residue_zero e).mpr ⟨2,h₂⟩⟩

include d hn in
theorem coefficient_count (B : Graviterra.Dyadic.Alphabet S) (hb : B.depth = N) :
    #(Choices (ordinaryCenter B)) = 2 ^ 𝔠 := by
  obtain ⟨e,he,_,hz⟩ := perturbation d hn
  exact fields_count (ordinaryCenter B) (center_bound d hn) (generators S N)
    (residue_independent d hn B hb) he hz

theorem gaussian_field_count (I : Type) [Fintype I] [Nonempty I]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian I u hu
    let B := gaussianAlphabet I u hu
    letI := rational G B.good
    #(Choices (ordinaryCenter B)) = 2 ^ 𝔠 := by
  let G := Shear.gaussian I u hu
  let B := gaussianAlphabet I u hu
  letI := rational G B.good
  letI : IsLocalRing (Center G) := gaussian_local I u hu
  exact coefficient_count (gaussian_dyadic I u hu) (depth_diverges I u hu) B rfl

#print axioms center_bound
#print axioms perturbation
#print axioms coefficient_count
#print axioms gaussian_field_count

end Graviterra.Hat.Arithmetic
