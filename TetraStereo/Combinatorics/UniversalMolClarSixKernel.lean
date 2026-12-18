import TetraStereo.Combinatorics.UniversalMolClarSixTrades

/-! # Coordinates on the kernel of the complete Z table

The signed collision polynomial at each index is divided by
its component count factor. The fixed-pair moment matrix then
has integral entries, and every invisible polynomial admits
coordinates in this basis.
-/
namespace TetraStereo.Clar.Patch50
open Finset Six Packed Columns MvPolynomial
open scoped Classical
noncomputable section

theorem subtract_generated {f g : Form} (hf : Generated G.edge f) (hg : Generated G.edge g) :
    Generated G.edge (f-g) := by
  rw [sub_eq_add_neg,←neg_one_mul g,←map_one C,←map_neg]
  exact .add hf (.scale _ hg)

theorem trade_generated (j : Fin 39) : Generated G.edge (trade j).contrast := by
  have l := trade_legal j
  apply subtract_generated
  · exact .atom ⟨duo ⟨_,l.p⟩ ⟨_,l.q⟩,Columns.factor _ _ _ rfl⟩
  exact .atom ⟨duo ⟨_,l.r⟩ ⟨_,l.s⟩,Columns.factor _ _ _ rfl⟩

theorem trade_zero (j : Fin 39) (x : Bits Idx) :
    eval (pt x) (trade j).contrast = 0 := by
  have u := congrArg (eval (pt x)) (trade j).interference
  rw [map_sub,portrait_z,portrait_z,(trade_overlap j).same,sub_self,map_mul,eval_C] at u
  exact (mul_eq_zero.mp u.symm).resolve_left (pow_ne_zero _ (by norm_num))

def kernelForm (a : Fin 39 → ℂ) :=
  ∑ j, C (a j / gain j) * (trade j).contrast

theorem kernel_test (a : Fin 39 → ℂ) {H : Idx → Bool} {T : List (Sites Idx)}
    {r : Fin 39 → ℂ}
    (h : ∀ j, testRow H T (trade j).contrast = gain j * r j) :
    testRow H T (kernelForm a) = ∑ j, a j * r j := by
  rw [kernelForm,row_expansion]
  exact sum_congr rfl fun j _ => by rw [h,←mul_assoc,div_mul_cancel₀ _ (gain_ne j)]

theorem kernel_coordinates {f : Form} (g : Generated G.edge f)
    (z : ∀ x, eval (pt x) f = 0) : ∃ a, f = kernelForm a := by
  have inv : Free (fun (j i : Fin 39) => (difference (witnesses j) i.val : ℂ)) :=
    (inverse_free inverse_ok).solve (by simp)
  obtain ⟨a,obs⟩ := inv.full (by simp) (fun i => testRow bothX (spectators i) f)
  refine ⟨a,supplementary g (Hull.sum _ _ (fun j _ => .scale _ (trade_generated j))) ?_ ?_⟩
  · intro x
    simp only [z,kernelForm,map_sum,map_mul,trade_zero,mul_zero,sum_const_zero]
  intro i
  rw [kernel_test a (r := fun j => (difference (witnesses j) i.val : ℂ)) (trade_row i)]
  exact (congrFun obs i).symm

assert_kernel_only kernel_coordinates
end
end TetraStereo.Clar.Patch50
