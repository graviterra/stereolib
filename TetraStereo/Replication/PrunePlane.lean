import TetraStereo.Replication.PruneEmpty
import Mathlib.Tactic.LinearCombination

/-!
Graviterra. In a feasible two-dimensional system of strict homogeneous
inequalities, at most two deletions can change the answer to any test.
-/
noncomputable section
namespace Replication.Prune
open Finset Module

variable {I J E : Type} [AddCommGroup E] [Module ℝ E]
  {A : J → E →ₗ[ℝ] ℝ} {L : I → E →ₗ[ℝ] ℝ} {V : Submodule ℝ E}

private theorem offdiag {a b c d e f x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h₁ : y*a + z*b = 0) (h₂ : x*c + z*d = 0) (h₃ : x*e + y*f = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have tot : (b*f*c + a*d*e)*x = 0 := by
    linear_combination b*f*h₂ + a*d*h₃ - d*f*h₁
  have pos : 0 < b*f*c + a*d*e :=
    add_pos (mul_pos (mul_pos hb hf) hc) (mul_pos (mul_pos ha hd) he)
  have hx := (mul_eq_zero.mp tot).resolve_left pos.ne'
  rw [hx, zero_mul, zero_add] at h₂ h₃
  exact ⟨hx, (mul_eq_zero.mp h₃).resolve_right hf.ne', (mul_eq_zero.mp h₂).resolve_right hd.ne'⟩

private theorem on_wall {j : J} (hf : feasible A V) (hn : needed L A V j) :
    ∃ v : V, A j v.val = 0 ∧ ∀ l, l ≠ j → 0 < A l v.val := by
  obtain ⟨y,hy,hya⟩ := hf
  obtain ⟨c,x,hx,hc,ho,hn⟩ := hn
  have neg : A j x ≤ 0 := by
    by_contra! hp
    exact hn ⟨x,hx,hc,fun l => by
      by_cases he : l = j
      · exact he.symm ▸ hp
      exact ho l he⟩
  let t := -(A j x) / (A j y)
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr neg) (hya j).le
  refine ⟨⟨x + t • y,V.add_mem hx (V.smul_mem t hy)⟩,?_,?_⟩
  · change A j (x + t • y) = 0
    rw [map_add, map_smul, smul_eq_mul, show t * A j y = -A j x from
      div_mul_cancel₀ _ (hya j).ne', add_neg_cancel]
  · intro l hl
    change 0 < A l (x + t • y)
    rw [map_add,map_smul,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (ho l hl) (mul_nonneg ht (hya l).le)

theorem plane_bound [FiniteDimensional ℝ E] [Fintype J] (L : I → E →ₗ[ℝ] ℝ)
    (hf : feasible A V) (dim : finrank ℝ V ≤ 2) : (active L A V).card ≤ 2 := by
  classical
  by_contra! hc
  let R := active L A V
  have cmp : Fintype.card (Fin 3) ≤ Fintype.card R := by simpa [R] using hc
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le cmp
  let idx (i : Fin 3) := (f i).val
  have inj : Function.Injective idx := fun _ _ he => f.injective (Subtype.ext he)
  have exists_v (i : Fin 3) : ∃ v : V, A (idx i) v.val = 0 ∧
      ∀ l, l ≠ idx i → 0 < A l v.val := on_wall hf (in_active.mp (f i).property)
  choose v diag pos using exists_v
  let g (i : Fin 3) := (A (idx i)).comp V.subtype
  have G (i j : Fin 3) (h : i ≠ j) : 0 < g i (v j) := pos j _ (inj.ne h)
  have gd (i : Fin 3) : g i (v i) = 0 := diag i
  have indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have eq (j : Fin 3) : c 0 * g j (v 0) + c 1 * g j (v 1) + c 2 * g j (v 2) = 0 := by
      simpa only [map_add,map_smul,smul_eq_mul,map_zero,Fin.sum_univ_three,add_assoc]
        using congrArg (g j) hc
    have a := eq 0
    have b := eq 1
    have d := eq 2
    rw [gd, mul_zero, zero_add] at a
    rw [gd, mul_zero, add_zero] at b d
    obtain ⟨h0,h1,h2⟩ := offdiag
      (G 0 1 (by decide)) (G 0 2 (by decide)) (G 1 0 (by decide))
      (G 1 2 (by decide)) (G 2 0 (by decide)) (G 2 1 (by decide)) a b d
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have bad := indep.fintype_card_le_finrank.trans dim
  simp at bad

#print axioms plane_bound

end Replication.Prune
