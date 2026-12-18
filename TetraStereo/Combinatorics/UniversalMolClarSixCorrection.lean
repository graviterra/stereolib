import TetraStereo.Combinatorics.UniversalMolClarSixAdaptive
import TetraStereo.Combinatorics.UniversalMolClarRanksReal

/-! # Positive realization of arbitrary signed corrections

Adding two auxiliary mixtures implements a signed displacement
of any magnitude. We use only unnormalized recovery at this step.
-/
namespace TetraStereo.Clar.Patch50.Cell
open Six Quantum Inertia Ranks Finset
open scoped Classical
noncomputable section

def funding (x : Param) : Index → ℝ :=
  Sum.elim (fun j => |x j|) (fun j => |x j|)

def allotment (x : Param) : Index → ℝ :=
  Sum.elim (fun j => |x j| + x j) (fun j => |x j| - x j)

theorem funding_pos (x : Param) : ∀ i, 0 ≤ funding x i := by
  rintro (j|j) <;> exact abs_nonneg _

theorem allotment_pos (x : Param) : ∀ i, 0 ≤ allotment x i := by
  rintro (j|j)
  · exact neg_le_iff_add_nonneg.mp (neg_le_abs _)
  exact sub_nonneg.mpr (le_abs_self _)

theorem financed (x : Param) :
    gram (pool atom (allotment x)) - gram (pool atom (funding x)) = perturb x := by
  rw [pool_gram _ (allotment_pos x),pool_gram _ (funding_pos x)]
  simp only [Fintype.sum_sum_type,atom,allotment,funding,Sum.elim_inl,Sum.elim_inr,
    ←sum_add_distrib,←sum_sub_distrib,perturb,LinearMap.coe_mk,AddHom.coe_mk]
  apply sum_congr rfl
  intro j _
  simp only [add_smul,sub_smul,smul_sub]
  abel

theorem pool_support (a : Index → ℝ) : Support.Drawn G.edge (pool atom a) := by
  apply pool_drawn
  rintro (i|i)
  · exact (trade_legal i).drawn
  exact (trade_legal i).swap.drawn

variable {r s : ℕ} {A : Ens Space r} {B : Ens Space s}

theorem join_support (a : Support.Drawn G.edge A) (b : Support.Drawn G.edge B) :
    Support.Drawn G.edge (joined A B) := by
  apply Support.drawn_iff.mpr
  intro j
  obtain ⟨i|i,rfl⟩ := finSumFinEquiv.surjective j
  · have e : Quantum.ket (joined A B) (finSumFinEquiv (.inl i)) = Quantum.ket A i := by
      funext x; simp [Quantum.ket,joined]
    rw [e]; exact Support.drawn_iff.mp a i
  have e : Quantum.ket (joined A B) (finSumFinEquiv (.inr i)) = Quantum.ket B i := by
    funext x; simp [Quantum.ket,joined]
  rw [e]; exact Support.drawn_iff.mp b i

theorem perturb_diagonal (x : Param) (z : Space) : perturb x z z = 0 := by
  have p (j) : gram (trade j).linked z z = gram (trade j).swap.linked z z :=
    (trade_overlap j).same z
  simp only [perturb,LinearMap.coe_mk,AddHom.coe_mk,sum_apply,Pi.smul_apply,Pi.sub_apply,
    p,sub_self,smul_zero,sum_const_zero]

theorem perturb_read (x : Param) (w : Word50) :
    pairing (matrix w) (perturb x) = slope x w := by
  simp only [perturb,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,map_sub,apply_pairing]
  simp only [←Complex.coe_smul,smul_eq_mul,slope,Quad.delta]

theorem perturb_probe (x : Param) (w : Word50) :
    (probe (matrix w) (perturb x) : ℂ) = slope x w := by
  rw [←perturb_read,←financed,map_sub,map_sub,Complex.ofReal_sub,apply_probe,apply_probe,
    apply_pairing,apply_pairing]

theorem correction (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (x : Param) :
    ∃ (C : Ens Space (r+width)) (D : Ens Space (s+width)), Support.Drawn G.edge C ∧
      Support.Drawn G.edge D ∧ SameZ C D ∧
      ∀ w, read C (matrix w) = read D (matrix w) ↔
        read A (matrix w) - read B (matrix w) = slope x w := by
  refine ⟨joined A (pool atom (funding x)),joined B (pool atom (allotment x)),
    join_support ha (pool_support _),join_support hb (pool_support _),?_,?_⟩
  · intro t
    have eq := perturb_diagonal x t
    rw [←financed,Pi.sub_apply,Pi.sub_apply] at eq
    rw [joined_gram,joined_gram,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,z t,
      sub_eq_zero.mp eq]
  intro w
  rw [←apply_pairing,←apply_pairing,←apply_pairing,←apply_pairing,←perturb_read,
    ←financed,joined_gram,joined_gram,map_add,map_add,map_sub]
  constructor <;> intro h <;> linear_combination h

assert_kernel_only perturb_probe
assert_kernel_only correction
end
end TetraStereo.Clar.Patch50.Cell
