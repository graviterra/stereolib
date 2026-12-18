import TetraStereo.Combinatorics.UniversalMolClarSixSixth

/-! # Combining two rank-two ensembles coherently

Cross the two column labels of the second ensemble before
addition. The new Gram matrix differs from the equal mixture
by an explicitly paired transition and its adjoint.
-/
namespace TetraStereo.Clar.Six
open Finset Equiv Inertia Quantum
open scoped Classical ComplexConjugate
noncomputable section

section
variable {H : Type*} {A B : Ens H 2}

def correlated (A B : Ens H 2) : Ens H 2 := fun x =>
  ![Dimer.d * (A x 0 + B x 1), Dimer.d * (A x 1 + B x 0)]

def bridge (A B : Ens H 2) (x y : H) :=
  conj (A x 0) * B y 1 + conj (A x 1) * B y 0

theorem correlated_real (a : RealColumns A) (b : RealColumns B) : RealColumns (correlated A B) := by
  unfold RealColumns at a b
  intro x j
  fin_cases j <;> simp [correlated,a,b]

theorem correlated_gram (A B : Ens H 2) (x y : H) :
    gram (correlated A B) x y = gram (blend A B) x y +
      (2:ℂ)⁻¹ * (bridge A B x y + bridge B A x y) := by
  have term (u v : ℂ) :
      conj (Dimer.d * u) * (Dimer.d * v) = (2:ℂ)⁻¹ * (conj u * v) := by
    rw [map_mul,Dimer.d_real,mul_mul_mul_comm,Dimer.d_sq]
  rw [blend_gram,gram,gram,gram,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [correlated,Matrix.cons_val_zero,Matrix.cons_val_one,term,bridge,map_add]
  ring

theorem correlated_drawn {I : Type*} [Fintype I] [DecidableEq I]
    {U V : Ens (Bits I) 2} {E : I → I → Prop} (u : Support.Drawn E U) (v : Support.Drawn E V) :
    Support.Drawn E (correlated U V) := by
  apply Support.drawn_iff.mpr
  have a := Support.drawn_iff.mp u
  have b := Support.drawn_iff.mp v
  intro j
  fin_cases j
  · exact Submodule.smul_mem _ Dimer.d (Submodule.add_mem _ (a 0) (b 1))
  exact Submodule.smul_mem _ Dimer.d (Submodule.add_mem _ (a 1) (b 0))

theorem correlated_energy [Fintype H] (A B : Ens H 2)
    (n : ∑ x, bridge A B x x = 0) (m : ∑ x, bridge B A x x = 0) :
    energy (correlated A B) = energy (blend A B) := by
  apply Complex.ofReal_injective
  rw [←read_energy,←read_energy]
  simp [Quantum.read,Quantum.pair,eye,correlated_gram,sum_add_distrib,←mul_sum,n,m]

end

theorem bridge_zero {I : Type*} [Fintype I] [DecidableEq I] (D : Quad I) :
    ∑ x, bridge D.linked D.swap.linked x x = 0 := by
  have n (p : Perm I) : ∑ x, Bonds.bond p x ^ 2 = 1 := by
    simpa only [form_eye,Star.bond_real,sq] using Bonds.bond_norm p
  have e (x : Bits I) : bridge D.linked D.swap.linked x x =
      (1/4:ℂ) * (Bonds.bond D.p x ^ 2 - Bonds.bond D.q x ^ 2 +
                   (Bonds.bond D.r x ^ 2 - Bonds.bond D.s x ^ 2)) := by
    rw [bridge,D.real,D.real]
    simp only [Quad.linked,Quad.swap,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  simp only [e,←mul_sum,sum_add_distrib,sum_sub_distrib,n,sub_self,add_zero,mul_zero]

assert_kernel_only correlated_gram
assert_kernel_only correlated_energy
assert_kernel_only bridge_zero
end
end TetraStereo.Clar.Six
