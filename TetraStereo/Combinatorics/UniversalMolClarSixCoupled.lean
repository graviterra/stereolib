import TetraStereo.Combinatorics.UniversalMolClarSixSkewGram

/-! # Reducing the number of columns from four to two

Replacing an incoherent sum by two coherently paired kets adds
a difference of rectangles to the original density difference.
Consequently the full X/Z discrepancy and all discrepancies
through order five are unchanged.
-/
namespace TetraStereo.Clar.Six.Inlay
open Finset Equiv Inertia Quantum
open scoped Classical
noncomputable section

variable {I J K : Type*} [Fintype K] (e : Inlay I J K) {D : Quad I}
  {u v : Perm J} {F : K → K → Prop}

def coupled (D : Quad I) (u v : Perm J) : Ens (Bits K) 2 :=
  correlated (e.extend D u).linked (e.extend D.swap v).linked

theorem coupled_real (D : Quad I) (u v : Perm J) : RealColumns (e.coupled D u v) :=
  correlated_real (Quad.real _) (Quad.real _)

theorem coupled_drawn [DecidableEq K] (a : (e.extend D u).Legal F)
    (b : (e.extend D v).Legal F) : Support.Drawn F (e.coupled D u v) :=
  correlated_drawn a.drawn b.swap.drawn

variable [Fintype I] [Fintype J]

theorem coupled_gram (D : Quad I) (u v : Perm J) (x y : Bits K) :
    gram (e.coupled D u v) x y - gram (e.coupled D.swap u v) x y =
      gram (e.mixture D u v) x y - gram (e.mixture D.swap u v) x y +
      (2:ℂ)⁻¹ * (shift (e.rectangle D.r D.s u v) x y -
        shift (e.rectangle D.p D.q u v) x y) := by
  have h := bridge_skew D (e.parts x).1 (e.parts y).1
  have t : D.swap.swap = D := rfl
  rw [coupled,coupled,correlated_gram,correlated_gram,mixture,mixture,rectangle_shift,rectangle_shift]
  simp only [extend_linked,bridge_attach,t]
  unfold skewBond
  unfold skewBond at h
  linear_combination ((Bonds.bond u (e.parts x).2 * Bonds.bond v (e.parts y).2 -
    Bonds.bond v (e.parts x).2 * Bonds.bond u (e.parts y).2) / 2) * h

theorem coupled_z (a : (e.extend D u).Overlap) (b : (e.extend D v).Overlap) :
    SameZ (e.coupled D u v) (e.coupled D.swap u v) := by
  intro x
  apply sub_eq_zero.mp
  rw [coupled_gram,mixture_same e a b,shift,shift,(rectangle_overlap e _ _ _ _).same,
    (rectangle_overlap e _ _ _ _).same]
  ring

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [DecidableEq J] in
theorem coupled_energy (a : (e.extend D u).Overlap) (b : (e.extend D v).Overlap) :
    energy (e.coupled D u v) = 1 := by
  rw [coupled,correlated_energy _ _ (e.bridge_sum D u v) (e.bridge_sum D.swap v u)]
  exact e.mixture_energy a b

omit [DecidableEq I] [DecidableEq J] in
theorem coupled_read (D : Quad I) (u v : Perm J) (w : Quantum.Word (Sites K)) :
    read (e.coupled D u v) (matrix w) - read (e.coupled D.swap u v) (matrix w) =
      read (e.mixture D u v) (matrix w) - read (e.mixture D.swap u v) (matrix w) +
      (2:ℂ)⁻¹ * ((e.rectangle D.r D.s u v).delta w - (e.rectangle D.p D.q u v).delta w) := by
  simp only [Quad.delta,Quantum.read,Quantum.pair,←sum_sub_distrib,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [←sub_mul,coupled_gram,shift,shift]
  ring

assert_kernel_only coupled_gram
assert_kernel_only coupled_z
assert_kernel_only coupled_energy
assert_kernel_only coupled_read
end
end TetraStereo.Clar.Six.Inlay
