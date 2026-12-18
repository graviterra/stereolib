import TetraStereo.Combinatorics.UniversalMolClarXYZCost

/-! # Isolating one physical column in the one-norm -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
open Product Quantum
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}

theorem isolate (c : Chart E) (A : Pair E → ℂ) (d : Pair E) (hd : d ∈ S) :
    mass (fun z => A d * ordered (edge c z) d) ≤ cost c S A := by
  induction h : depth c S using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases big : 1 < S.card
    · obtain ⟨T,t,m,b⟩ := reduce_cost big c A hd
      rw [h] at m
      exact (ih _ m t rfl).trans b
    have g : total c S A = fun z => A d * ordered (edge c z) d := by
      funext z
      exact sum_eq_single_of_mem d hd
        (fun i hi m => (big (one_lt_card.mpr ⟨i,hi,d,hd,m⟩)).elim)
    rw [←g]
    exact le_mul_of_one_le_left (positive _) (one_le_pow₀ (by norm_num))

def affinity (c : Chart E) (P Q : Drawing E) : ℝ := ∑ z, size c P z * size c Q z

theorem column (c : Chart E) (A : Pair E → ℂ) (d : Pair E) :
    ‖A d‖ * affinity c d.1 d.2 ≤
    2 ^ (live c univ).card * mass (fun z => Protocol.test (scheme c) z A) := by
  have e := isolate c (fun d => A d * (conj (prefactor c) * prefactor c)) d (mem_univ _)
  have h : total c univ (fun d => A d * (conj (prefactor c) * prefactor c)) =
      fun z => Protocol.test (scheme c) z A := funext (rescaled c A)
  rw [cost,h] at e
  refine le_trans (le_of_eq ?_) e
  rw [affinity,mul_sum,mass]
  apply sum_congr rfl
  intro z _
  have k : ‖probe E (projection c z) d‖ = size c d.1 z * size c d.2 z := by
    change ‖form (code E d.2) (code E d.1) (effect (setting c z))‖ = _
    rw [form_effect,norm_mul,Complex.norm_conj,mul_comm]
    rfl
  rw [←k,←norm_mul,projection,Protocol.coeffs,mul_assoc (A d)]
  rfl

assert_kernel_only isolate
assert_kernel_only column
end
end TetraStereo.Clar.XYZ
