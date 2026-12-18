import TetraStereo.Combinatorics.UniversalMolClarSixTransition
import TetraStereo.Combinatorics.UniversalMolClarSixQuad

/-! # Splitting the real interference term into two directed transitions -/
namespace TetraStereo.Clar.Six.Quad
open Finset Equiv Inertia Quantum
open scoped Classical
noncomputable section
variable {I : Type*} (D : Quad I)

def reverse : Quad I := ⟨D.q,D.p,D.s,D.r⟩

theorem universal : D.Legal (fun _ _ => True) :=
  ⟨fun _ => trivial,fun _ => trivial,fun _ => trivial,fun _ => trivial⟩

variable [Fintype I] [DecidableEq I]

def residual (w : Quantum.Word (Sites I)) :=
  transition D.p D.q w - transition D.r D.s w

def delta (w : Quantum.Word (Sites I)) :=
  read D.linked (matrix w) - read D.swap.linked (matrix w)

theorem directed (w : Quantum.Word (Sites I)) :
    2 * D.delta w = D.residual w + D.reverse.residual w := by
  simp only [delta,Quantum.read,Quantum.pair,residual,transition,form,←sum_sub_distrib,
    ←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [gram,gram,Fin.sum_univ_two,Fin.sum_univ_two]
  simp [linked,reverse,swap,Star.bond_real,map_ofNat]
  ring

variable {D} {w : Quantum.Word (Sites I)}

theorem Overlap.small (h : D.Overlap) (l : weight w ≤ 3) : D.delta w = 0 :=
  sub_eq_zero.mpr (up_to_iff.mp (agree_three D.universal h) _ l)

theorem Overlap.two (h : D.Overlap) (l : weight w ≤ 2) :
    D.residual w = 0 ∧ D.reverse.residual w = 0 := by
  have e : D.residual w = D.reverse.residual w := by
    rw [residual,residual,reverse,transition_two D.p D.q l,transition_two D.r D.s l]
  have t := D.directed w
  rw [h.small (by omega),←e] at t
  rw [←e]
  constructor <;> linear_combination -t / 2

assert_kernel_only directed
assert_kernel_only Overlap.two
end
end TetraStereo.Clar.Six.Quad
