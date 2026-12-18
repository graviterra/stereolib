import TetraStereo.Combinatorics.UniversalMolClarSixLowCost

/-! # Two skew transitions hide a real density difference

A rectangle exchanges the auxiliary matchings in a pair of
doubled drawings. Its density difference factors into two skew
transition forms. Any X/Z word kills both factors and weight at
most five kills at least one.
-/
namespace TetraStereo.Clar.Six
open Equiv Inertia Letter Quantum
open scoped Classical ComplexConjugate
noncomputable section

variable {I J K : Type*}

theorem transition_xz [Fintype I] [DecidableEq I] (p q : Perm I)
    {w : Quantum.Word (Sites I)} (h : RealWord w) :
    transition p q w = transition q p w := by
  have k : occurs Y w = 0 := by unfold RealWord at h; simp [occurs,h]
  rw [transition,transition,Circle.form_reverse w (Bonds.bond p) (Bonds.bond q)]
  simp only [form,map_sum,map_mul,Star.bond_real,matrix_conj,k,pow_zero,one_mul]

namespace Inlay
variable (e : Inlay I J K) (p q : Perm I) (u v : Perm J)

def rectangle : Quad K := ⟨e.splice p u,e.splice q v,e.splice p v,e.splice q u⟩

theorem rectangle_legal {D : Quad I} {F : K → K → Prop}
    (a : (e.extend D u).Legal F) (b : (e.extend D v).Legal F) :
    (e.rectangle D.p D.q u v).Legal F := ⟨a.p,b.q,b.p,a.q⟩

variable [Fintype I] [Fintype J] [Fintype K]

theorem rectangle_overlap : (e.rectangle p q u v).Overlap := by
  intro x
  simp only [rectangle,splice_bond]
  ring

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem rectangle_delta (w : Quantum.Word (Sites K)) :
    2 * (e.rectangle p q u v).delta w =
      (transition p q (e.parts w).1 - transition q p (e.parts w).1) *
      (transition u v (e.parts w).2 - transition v u (e.parts w).2) := by
  rw [Quad.directed]
  simp only [Quad.residual,Quad.reverse,rectangle,transition_split]
  ring

theorem rectangle_five {w : Quantum.Word (Sites K)} (l : weight w ≤ 5) :
    (e.rectangle p q u v).delta w = 0 := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [rectangle_delta,mul_zero]
  rw [e.word_weight] at l
  by_cases low : weight (e.parts w).1 ≤ 2
  · rw [transition_two p q low,sub_self,zero_mul]
  rw [transition_two u v (w := (e.parts w).2) (by omega),sub_self,mul_zero]

theorem rectangle_xz {w : Quantum.Word (Sites K)} (h : RealWord w) :
    (e.rectangle p q u v).delta w = 0 := by
  have r : RealWord (e.parts w).1 := fun i => h (e.sites (.inl i))
  rw [←mul_right_inj' (by norm_num : (2:ℂ) ≠ 0),rectangle_delta,
    transition_xz p q r,sub_self,zero_mul,mul_zero]

theorem rectangle_products :
    Products (e.rectangle p q u v).linked (e.rectangle p q u v).swap.linked :=
  products_iff.mpr fun _ h => sub_eq_zero.mp (e.rectangle_xz p q u v h)

assert_kernel_only rectangle_delta
assert_kernel_only rectangle_five
assert_kernel_only rectangle_products
end Inlay
end
end TetraStereo.Clar.Six
