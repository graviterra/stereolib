import TetraStereo.Combinatorics.UniversalMolClarSixSkew

/-! # Full product data can miss a six-body real density observable

Two disjoint matching choices suffice. The same fifty-site patch
already exhibits the failure, with just two real columns per
mixture. Every five-site reduction agrees.
-/
namespace TetraStereo.Clar
open Equiv Six Quantum
open scoped Classical
noncomputable section

namespace Six.Inlay
variable {I J K : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype K]
  (e : Inlay I J K) {p q : Perm I} {u v : Perm J} {i : I} {j : J}

def sixth (p q : Perm I) (u v : Perm J) (i : I) (j : J) :=
  e.parts.symm (chirality p q i,chirality u v j)

omit [DecidableEq K] in
theorem sixth_weight (a : p i ≠ q i) (b : u j ≠ v j) :
    weight (e.sixth p q u v i j) = 6 := by
  rw [e.word_weight,sixth,Equiv.apply_symm_apply,chirality_weight a,chirality_weight b]

theorem sixth_gap (a : p i ≠ q i) (b : u j ≠ v j) :
    (e.rectangle p q u v).delta (e.sixth p q u v i j) ≠ 0 := by
  apply right_ne_zero_of_mul (a := (2:ℂ))
  rw [rectangle_delta,sixth,Equiv.apply_symm_apply]
  exact mul_ne_zero (skew a) (skew b)

theorem sixth_misses (a : p i ≠ q i) (b : u j ≠ v j) :
    ¬ UpTo 6 (e.rectangle p q u v).linked (e.rectangle p q u v).swap.linked := by
  intro h
  exact e.sixth_gap a b (sub_eq_zero.mpr (up_to_iff.mp h _ (e.sixth_weight a b).le))

assert_kernel_only sixth_gap
assert_kernel_only sixth_misses
end Six.Inlay

namespace Patch50.Extension
def box := inclusion.rectangle core.p core.q u v

theorem box_legal : box.Legal G.edge := inclusion.rectangle_legal u v first_ok.1 second_ok.1

theorem box_overlap : box.Overlap := inclusion.rectangle_overlap _ _ _ _

theorem box_products : Products box.linked box.swap.linked := inclusion.rectangle_products _ _ _ _

theorem box_five : UpTo 5 box.linked box.swap.linked :=
  up_to_iff.mpr fun _ l => sub_eq_zero.mp (inclusion.rectangle_five _ _ _ _ l)

theorem box_misses : ¬ UpTo 6 box.linked box.swap.linked :=
  inclusion.sixth_misses (show core.p 0 ≠ core.q 0 by decide +kernel)
    (show u 0 ≠ v 0 by decide +kernel)

theorem box_example :
    RealColumns box.linked ∧ RealColumns box.swap.linked ∧
    Support.Drawn G.edge box.linked ∧ Support.Drawn G.edge box.swap.linked ∧
    energy box.linked = 1 ∧ energy box.swap.linked = 1 ∧
    Products box.linked box.swap.linked ∧ UpTo 5 box.linked box.swap.linked ∧
    ¬ UpTo 6 box.linked box.swap.linked := by
  refine ⟨box.real,box.swap.real,box_legal.drawn,box_legal.swap.drawn,?_,?_,
    box_products,box_five,box_misses⟩
  · exact Complex.ofReal_injective (by rw [←read_energy,box_overlap.unit,Complex.ofReal_one])
  exact Complex.ofReal_injective (by rw [←read_energy,box_overlap.swap.unit,Complex.ofReal_one])

assert_kernel_only box_example
end Patch50.Extension
end
end TetraStereo.Clar
