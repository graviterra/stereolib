import TetraStereo.Combinatorics.UniversalMolClarSixBonds

/-! # Trading two coincident overlap columns

The two real subnormalized states (P+Q)/2 and (R-S)/2 form
a density operator. Interchanging the two pairs gives another
one with the same Z distribution and all three-spin marginals.
-/
namespace TetraStereo.Clar.Six
open Finset Equiv Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

structure Quad (I : Type*) where
  p : Perm I
  q : Perm I
  r : Perm I
  s : Perm I

namespace Quad
variable {I : Type*} {E : I → I → Prop} {D : Quad I}

def swap (D : Quad I) : Quad I := ⟨D.r,D.s,D.p,D.q⟩

structure Legal (D : Quad I) (E : I → I → Prop) : Prop where
  p : Allowed E D.p
  q : Allowed E D.q
  r : Allowed E D.r
  s : Allowed E D.s

theorem Legal.swap (h : D.Legal E) : D.swap.Legal E := ⟨h.r,h.s,h.p,h.q⟩

variable [Fintype I]

def Overlap (D : Quad I) := ∀ x, Bonds.bond D.p x * Bonds.bond D.q x =
    Bonds.bond D.r x * Bonds.bond D.s x

theorem Overlap.swap (h : D.Overlap) : D.swap.Overlap := fun x => (h x).symm

def linked (D : Quad I) : Ens (Bits I) 2 := fun x =>
  ![(2:ℂ)⁻¹ * (Bonds.bond D.p x + Bonds.bond D.q x),
    (2:ℂ)⁻¹ * (Bonds.bond D.r x - Bonds.bond D.s x)]

theorem real (D : Quad I) : RealColumns D.linked := by
  intro x j
  fin_cases j <;> simp [linked,Star.bond_real,map_ofNat]

theorem Overlap.diag (h : D.Overlap) (x : Bits I) :
    gram D.linked x x = (1/4:ℂ) *
      (Bonds.bond D.p x ^ 2 + Bonds.bond D.q x ^ 2 +
       Bonds.bond D.r x ^ 2 + Bonds.bond D.s x ^ 2) := by
  rw [gram,Fin.sum_univ_two,D.real,D.real]
  simp only [linked,Matrix.cons_val_zero,Matrix.cons_val_one]
  linear_combination h x / 2

theorem Overlap.same (h : D.Overlap) : SameZ D.linked D.swap.linked := by
  intro x
  rw [h.diag,h.swap.diag,Quad.swap]
  ring

variable [DecidableEq I]

theorem Overlap.unit (h : D.Overlap) : read D.linked eye = 1 := by
  have n (p : Perm I) : ∑ x, Bonds.bond p x ^ 2 = 1 := by
    simpa only [form_eye,Star.bond_real,sq] using Bonds.bond_norm p
  simp [Quantum.read,Quantum.pair,eye,h.diag,←mul_sum,sum_add_distrib,n]
  norm_num

theorem Legal.drawn (h : D.Legal E) : Support.Drawn E D.linked := by
  apply Support.drawn_iff.mpr
  intro j
  fin_cases j
  · exact Submodule.smul_mem _ (2:ℂ)⁻¹ (Submodule.add_mem _ (bond_mem h.p) (bond_mem h.q))
  exact Submodule.smul_mem _ (2:ℂ)⁻¹ (Submodule.sub_mem _ (bond_mem h.r) (bond_mem h.s))

theorem agree_three (h : D.Legal E) (o : D.Overlap) : UpTo 3 D.linked D.swap.linked := by
  apply up_to_iff.mpr
  exact fun _ small => three_readings (invariant_of_drawn h.drawn)
    (invariant_of_drawn h.swap.drawn) o.same (real_difference D.real D.swap.real) small

assert_kernel_only Overlap.unit
assert_kernel_only agree_three
end Quad
end
end TetraStereo.Clar.Six
