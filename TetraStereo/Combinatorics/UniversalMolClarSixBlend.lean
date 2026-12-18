import TetraStereo.Combinatorics.UniversalMolClarSixBonds

/-! # An equal mixture of two rank-at-most-two operators -/
namespace TetraStereo.Clar.Six
open Finset Inertia Quantum
open scoped Classical ComplexConjugate
noncomputable section

variable {H : Type*} {A B C D : Ens H 2}

def blend (A B : Ens H 2) : Ens H 4 := fun x =>
  ![Dimer.d * A x 0,Dimer.d * A x 1,Dimer.d * B x 0,Dimer.d * B x 1]

theorem blend_real (a : RealColumns A) (b : RealColumns B) : RealColumns (blend A B) := by
  unfold RealColumns at a b
  intro x j
  fin_cases j <;> simp [blend,a,b]

theorem blend_gram (A B : Ens H 2) (x y : H) :
    gram (blend A B) x y = (2:ℂ)⁻¹ * (gram A x y + gram B x y) := by
  have term (u v : ℂ) :
      conj (Dimer.d * u) * (Dimer.d * v) = (2:ℂ)⁻¹ * (conj u * v) := by
    rw [map_mul,Dimer.d_real,mul_mul_mul_comm,Dimer.d_sq]
  rw [gram,Fin.sum_univ_four]
  change conj (Dimer.d * A x 0) * (Dimer.d * A y 0) +
    conj (Dimer.d * A x 1) * (Dimer.d * A y 1) +
    conj (Dimer.d * B x 0) * (Dimer.d * B y 0) +
    conj (Dimer.d * B x 1) * (Dimer.d * B y 1) = _
  rw [term,term,term,term,gram,gram,Fin.sum_univ_two,Fin.sum_univ_two]
  ring

theorem blend_z (ac : SameZ A C) (bd : SameZ B D) : SameZ (blend A B) (blend C D) := by
  intro x
  rw [blend_gram,blend_gram,ac,bd]

theorem blend_read [Fintype H] (A B : Ens H 2) (M : Obs H) :
    read (blend A B) M = (2:ℂ)⁻¹ * (read A M + read B M) := by
  simp only [Quantum.read,Quantum.pair,blend_gram,mul_assoc,add_mul,sum_add_distrib,←mul_sum]

theorem blend_delta [Fintype H] (A B C D : Ens H 2) (M : Obs H) :
    read (blend A B) M - read (blend C D) M =
      (2:ℂ)⁻¹ * ((read A M - read C M) - (read D M - read B M)) := by
  rw [blend_read,blend_read]
  ring

theorem blend_energy [Fintype H] (a : read A eye = 1) (b : read B eye = 1) :
    energy (blend A B) = 1 := by
  apply Complex.ofReal_injective
  rw [←read_energy,blend_read,a,b]
  norm_num

theorem blend_drawn {I : Type*} [Fintype I] [DecidableEq I]
    {U V : Ens (Bits I) 2} {E : I → I → Prop} (u : Support.Drawn E U) (v : Support.Drawn E V) :
    Support.Drawn E (blend U V) := by
  apply Support.drawn_iff.mpr
  have a := Support.drawn_iff.mp u
  have b := Support.drawn_iff.mp v
  intro j
  fin_cases j
  · exact Submodule.smul_mem _ Dimer.d (a 0)
  · exact Submodule.smul_mem _ Dimer.d (a 1)
  · exact Submodule.smul_mem _ Dimer.d (b 0)
  exact Submodule.smul_mem _ Dimer.d (b 1)

assert_kernel_only blend_read
assert_kernel_only blend_drawn
end
end TetraStereo.Clar.Six
