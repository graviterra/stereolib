import TetraStereo.Combinatorics.UniversalMolClarSixCoherence

/-! # Gram identities for crossed amplitudes on disjoint sets of spins -/
namespace TetraStereo.Clar.Six
open Finset Equiv Inertia Quantum
open scoped Classical ComplexConjugate
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def skewBond (p q : Perm I) (x y : Bits I) :=
  Bonds.bond p x * Bonds.bond q y - Bonds.bond q x * Bonds.bond p y

def shift (D : Quad I) (x y : Bits I) := gram D.linked x y - gram D.swap.linked x y

theorem bridge_skew (D : Quad I) (x y : Bits I) :
    bridge D.linked D.swap.linked x y - bridge D.swap.linked D.linked x y =
      (2:ℂ)⁻¹ * (skewBond D.r D.s x y - skewBond D.p D.q x y) := by
  rw [bridge,bridge,D.real,D.real,D.swap.real,D.swap.real,skewBond,skewBond]
  simp only [Quad.linked,Quad.swap,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

namespace Inlay
variable (e : Inlay I J K)

omit [Fintype I] [Fintype K] in
theorem bridge_attach (A B : Ens (Bits I) 2) (u v : Perm J) (x y : Bits K) :
    bridge (e.attach A u) (e.attach B v) x y =
      bridge A B (e.parts x).1 (e.parts y).1 *
        (Bonds.bond u (e.parts x).2 * Bonds.bond v (e.parts y).2) := by
  simp only [bridge,attach,map_mul,Star.bond_real]
  ring

theorem bridge_extend (D : Quad I) (u v : Perm J) (x y : Bits K) :
    bridge (e.extend D u).linked (e.extend D.swap v).linked x y =
      bridge D.linked D.swap.linked (e.parts x).1 (e.parts y).1 *
        (Bonds.bond u (e.parts x).2 * Bonds.bond v (e.parts y).2) := by
  rw [extend_linked,extend_linked,bridge_attach]

theorem bridge_sum [DecidableEq I] [DecidableEq K] (D : Quad I) (u v : Perm J) :
    ∑ x, bridge (e.extend D u).linked (e.extend D.swap v).linked x x = 0 := by
  simp only [bridge_extend]
  rw [separated_sum e.parts (fun x => bridge D.linked D.swap.linked x x)
    (fun y => Bonds.bond u y * Bonds.bond v y),bridge_zero,zero_mul]

theorem rectangle_shift (p q : Perm I) (u v : Perm J) (x y : Bits K) :
    shift (e.rectangle p q u v) x y =
      (2:ℂ)⁻¹ * (skewBond p q (e.parts x).1 (e.parts y).1 *
        skewBond u v (e.parts x).2 (e.parts y).2) := by
  simp only [shift,gram,Fin.sum_univ_two,Quad.linked,Quad.swap,Matrix.cons_val_zero,
    Matrix.cons_val_one,rectangle,skewBond,splice_bond,map_mul,map_add,map_sub,map_inv₀,
    map_ofNat,Star.bond_real]
  ring

assert_kernel_only bridge_sum
assert_kernel_only rectangle_shift
end Inlay
end
end TetraStereo.Clar.Six
