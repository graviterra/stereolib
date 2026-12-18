import TetraStereo.Combinatorics.UniversalMolClarSixTensor
import TetraStereo.Combinatorics.UniversalMolClarSixBlend

/-! # A disjoint switch raises the first detectable order by two

Opposite pair trades in the two components of an equal mixture
produce a product of differences. Every five-site test sees at
most three core sites or at most one of the added sites.
-/
namespace TetraStereo.Clar.Six.Inlay
open Equiv Quantum
open scoped Classical
noncomputable section

variable {I J K : Type*} [Fintype K] (e : Inlay I J K)
  {D : Quad I} {u v : Perm J} {F : K → K → Prop}

def mixture (D : Quad I) (u v : Perm J) : Ens (Bits K) 4 :=
  blend (e.extend D u).linked (e.extend D.swap v).linked

theorem mixture_real (D : Quad I) (u v : Perm J) : RealColumns (e.mixture D u v) :=
  blend_real (Quad.real _) (Quad.real _)

theorem mixture_same (a : (e.extend D u).Overlap) (b : (e.extend D v).Overlap) :
    SameZ (e.mixture D u v) (e.mixture D.swap u v) :=
  blend_z a.same b.swap.same

variable [DecidableEq K]

theorem mixture_drawn (a : (e.extend D u).Legal F) (b : (e.extend D v).Legal F) :
    Support.Drawn F (e.mixture D u v) :=
  blend_drawn a.drawn b.swap.drawn

theorem mixture_energy (a : (e.extend D u).Overlap) (b : (e.extend D v).Overlap) :
    energy (e.mixture D u v) = 1 := blend_energy a.unit b.swap.unit

def change (D : Quad I) (u : Perm J) (O : Obs (Bits K)) :=
  read (e.extend D u).linked O - read (e.extend D u).swap.linked O

theorem mixture_change (D : Quad I) (u v : Perm J) (O : Obs (Bits K)) :
    read (e.mixture D u v) O - read (e.mixture D.swap u v) O =
      (2:ℂ)⁻¹ * (e.change D u O - e.change D v O) :=
  blend_delta _ _ _ _ _

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem change_factor (D : Quad I) (u : Perm J) (w : Quantum.Word (Sites K)) :
    e.change D u (matrix w) =
      (read D.linked (matrix (e.parts w).1) - read D.swap.linked (matrix (e.parts w).1)) *
      read (vector (Bonds.bond u)) (matrix (e.parts w).2) := by
  rw [change,←extend_swap,extend_linked,extend_linked,attach_read,attach_read,sub_mul]

theorem agree_five {E : I → I → Prop} (g : D.Legal E) (h : D.Overlap) (u v : Perm J) :
    UpTo 5 (e.mixture D u v) (e.mixture D.swap u v) := by
  apply up_to_iff.mpr
  intro w k
  apply sub_eq_zero.mp
  rw [mixture_change,change_factor,change_factor]
  rw [e.word_weight] at k
  by_cases t : weight (e.parts w).1 ≤ 3
  · rw [up_to_iff.mp (Quad.agree_three g h) _ t,sub_self,zero_mul,zero_mul,sub_self,mul_zero]
  rw [bond_one u v _ (by omega),sub_self,mul_zero]

assert_kernel_only mixture_same
assert_kernel_only mixture_drawn
assert_kernel_only mixture_energy
assert_kernel_only agree_five
end
end TetraStereo.Clar.Six.Inlay
