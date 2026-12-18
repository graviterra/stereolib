import TetraStereo.Combinatorics.UniversalMolClarPhysicalScale

/-! # The two normalized 38-spin states and their four laboratory probabilities

The tests use R3 and L4 in that order. Other sites have physical
bit one on the left and zero on the right. The Boolean true labels
the negative eigenvalue of a physical X probe.
-/
namespace TetraStereo.Clar.Physical
open Quantum Patch38 MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section

def ψ38 := vector (state p q r s)
def φ38 := vector (state r s p q)

theorem pair38 : collision p q r s := Patch38.loss.same

theorem stored38 :
    Support.convert (ket ψ38 0) = Matching.outcomes (C (Dimer.d^19) * Patch38.ψ) ∧
    Support.convert (ket φ38 0) = Matching.outcomes (C (Dimer.d^19) * Patch38.φ) := by
  have k : Fintype.card Idx = 19 := Fintype.card_fin _
  have a := convert_state p q r s
  have b := convert_state r s p q
  rw [formal,k] at a b
  exact ⟨a,b⟩

theorem normalized38 :
    Support.Drawn G.edge ψ38 ∧ Support.Drawn G.edge φ38 ∧
    read ψ38 eye = 1 ∧ read φ38 eye = 1 ∧ SameZ ψ38 φ38 ∧ Through 1 ψ38 φ38 := by
  have a : Support.Drawn G.edge ψ38 := drawn_state p q r s
  have b : Support.Drawn G.edge φ38 := drawn_state r s p q
  have g : collision r s p q := Eq.symm pair38
  have m : read ψ38 eye = 1 := pair38.unit
  have n : read φ38 eye = 1 := g.unit
  exact ⟨a,b,m,n,pair38.same,(one a m b n).mpr pair38.same⟩

theorem signed38 (x y : Bool) :
    read ψ38 (edgeTest 3 4 x y) = (if x = y then 1 else 9) / 2^23 ∧
    read φ38 (edgeTest 3 4 x y) = 5 / 2^23 := by
  have a : used p q 3 4 := by unfold used; decide +kernel
  have b : ¬used r s 3 4 := by unfold used; decide +kernel
  have k := pair38.four a b x y
  rw [show Fintype.card Idx = 19 from Fintype.card_fin _] at k
  exact k

theorem conversion38 :
    read ψ38 (edgeTest 3 4 false true) - read φ38 (edgeTest 3 4 false true) =
    4 / 2^19 * (eval (Stripe.edgePoint (3:Idx) 4) (normSq Patch38.ψ) -
      eval (Stripe.edgePoint (3:Idx) 4) (normSq Patch38.φ)) := by
  have a := edge_scale stored38.1 (Columns.thin (sample_mem p q r s)) 3 4
  have b := edge_scale stored38.2 (Columns.thin (sample_mem r s p q)) 3 4
  change read ψ38 _ = _ at a
  change read φ38 _ = _ at b
  rw [a,b,←mul_sub,map_pow,Dimer.d_real,←mul_pow,Dimer.d_sq,inv_pow,div_eq_mul_inv]

theorem sign_change38 :
    read ψ38 (edgeTest 3 4 false true) - read φ38 (edgeTest 3 4 false true) = 1/2^21 ∧
    read ψ38 (edgeTest 3 4 false false) - read φ38 (edgeTest 3 4 false false) = -(1/2^21) := by
  have k : read ψ38 (edgeTest 3 4 false true) -
      read φ38 (edgeTest 3 4 false true) = 1/2^21 := by
    rw [conversion38,Patch38.separates]
    norm_num
  refine ⟨k,?_⟩
  rw [edge_sign normalized38.2.2.2.2.2,k]
  norm_num [sign]

theorem distinguishes38 (x y : Bool) :
    read ψ38 (edgeTest 3 4 x y) ≠ read φ38 (edgeTest 3 4 x y) := by
  rw [(signed38 x y).1,(signed38 x y).2]
  split <;> norm_num

assert_kernel_only stored38
assert_kernel_only normalized38
assert_kernel_only signed38
assert_kernel_only conversion38
assert_kernel_only sign_change38
assert_kernel_only distinguishes38
end
end TetraStereo.Clar.Physical
