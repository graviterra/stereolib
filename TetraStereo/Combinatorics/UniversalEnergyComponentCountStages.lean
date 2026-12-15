import TetraStereo.Combinatorics.UniversalEnergyComponentCountFibre
import TetraStereo.Combinatorics.UniversalEnergyComponentCountMargins

/-!
# An increasing compact exhaustion of every Boolean polynomial fibre

One additional real parameter bounds the coordinates. A second controls
a positive margin on the strict inequalities in the positive formula.
The syntax of the family stays fixed for all stages and all parameters.
Only pointwise exhaustion is claimed. An entire compact subset of the
fibre need not fit into any one stage.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.ComponentCount

open Set Filter

variable {α β : Type} (xs : List α) (F : Formula (α ⊕ β)) (b : β → ℝ)

def stageF : Formula (α ⊕ Bool ⊕ β) :=
  let N : Expr (α ⊕ Bool ⊕ β) := .var (.inr (.inl false))
  .and (.all xs fun i => .and (.le (-N) (.var (.inl i))) (.le (.var (.inl i)) N))
    ((positive F true).marginF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) (.inr (.inl true)))

noncomputable def stage (n : ℕ) : Bool ⊕ β → ℝ :=
  Sum.elim (fun k => if k then 1/((n:ℝ)+1) else n) b

theorem mem_stage (n : ℕ) (x : α → ℝ) :
    x ∈ fibre (stageF xs F) (stage b n) ↔
      (∀ i ∈ xs, -(n:ℝ) ≤ x i ∧ x i ≤ n) ∧
      (positive F true).safe (Sum.elim x b) (1/((n:ℝ)+1)) := by
  have e : Sum.elim x (stage b n) ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) = Sum.elim x b := by
    funext i
    cases i <;> rfl
  simp only [fibre,mem_setOf_eq,stageF,Formula.Holds,Formula.holds_all,Expr.eval_neg,
    Positive.marginF_iff,e]
  rfl

theorem stage_mono : Monotone (fun n => fibre (stageF xs F) (stage b n)) := by
  intro m n h x hx
  have le : (m:ℝ) ≤ n := by exact_mod_cast h
  obtain ⟨box,ok⟩ := (mem_stage xs F b m x).mp hx
  refine (mem_stage xs F b n x).mpr ⟨fun i hi => ?_,?_⟩
  · exact ⟨(neg_le_neg le).trans (box i hi).1,(box i hi).2.trans le⟩
  exact Positive.safe_mono _ _ (one_div_le_one_div_of_le (by positivity) (add_le_add_left le 1)) ok

theorem stage_cover : (⋃ n, fibre (stageF xs F) (stage b n)) = fibre F b := by
  ext x
  rw [mem_iUnion]
  have equiv : (positive F true).Holds (Sum.elim x b) ↔ x ∈ fibre F b := by
    rw [Positive.positive_iff]
    rfl
  constructor
  · rintro ⟨n,hn⟩
    apply equiv.mp
    exact Positive.safe_implies _ _ (by positivity) ((mem_stage xs F b n x).mp hn).2
  intro hx
  have box : ∀ᶠ n : ℕ in atTop, ∀ i ∈ xs, -(n:ℝ) ≤ x i ∧ x i ≤ n := by
    apply xs.finite_toSet.eventually_all.mpr
    intro i _
    obtain ⟨m,hm⟩ := exists_nat_gt |x i|
    filter_upwards [eventually_ge_atTop m] with n h
    exact abs_le.mp (hm.le.trans (by exact_mod_cast h))
  obtain ⟨n,hn,ok⟩ := (box.and (Positive.eventually_safe _ _ (equiv.mpr hx))).exists
  exact ⟨n,(mem_stage xs F b n x).mpr ⟨hn,ok⟩⟩

theorem stage_compact (full : ∀ i, i ∈ xs) (n : ℕ) :
    IsCompact (fibre (stageF xs F) (stage b n)) := by
  have cont : Continuous (fun x : α → ℝ => Sum.elim x b) := by
    apply continuous_pi
    rintro (i|j)
    · exact continuous_apply i
    exact continuous_const
  have eq : fibre (stageF xs F) (stage b n) =
      univ.pi (fun _ => Icc (-(n:ℝ)) n) ∩
        (fun x => Sum.elim x b) ⁻¹' {u | (positive F true).safe u (1/((n:ℝ)+1))} := by
    ext x
    simp only [mem_stage,mem_inter_iff,mem_preimage,mem_setOf_eq,Set.mem_pi,mem_univ,
      true_implies,full,mem_Icc]
  rw [eq]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    ((Positive.safe_closed _ _).preimage cont)

assert_kernel_only stage_mono
assert_kernel_only stage_cover
assert_kernel_only stage_compact

end TetraStereo.Combinatorics.Universal.Energy.ComponentCount
