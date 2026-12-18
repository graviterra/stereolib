import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackStep

/-! # At the root each cut is a coin and at a leaf it is deterministic -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch Feedback
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {r : Bool}
  {y : Sites I → Z} {L : (Sites I → Z) → Sites I → Z → Bra}

omit [Fintype I] in
theorem Layout.experiment_start (r : Bool) (pad : Z) (f : ∀ i, Frame (F i)) (b c) :
    l.experiment r pad (fun _ => false) F (fun _ => pad) b c = Hidden.trials r b c := by
  have t (j) : rear pad ((l.groups (fun _ => false)).2 j)
      ((l.groups F).2 j) ((l.groups (fun _ => pad)).2 j) = 1 :=
    rear_start pad (l.tail_frame f j)
  have a (i b) : marginal pad ((l.groups (fun _ => false)).1 i)
      ((l.groups F).1 i) ((l.groups (fun _ => pad)).1 i) b = 1 := by
    change marginal pad (fun _ => false) _ (fun _ => pad) _ = 1
    rw [marginal,root_segment,law_total (l.head_frame f i)]
  simp only [experiment,partialCut,t,a,cut_root,prod_const_one,mul_one,Hidden.trials]

theorem Layout.experiment_end (pad : Z) (y : Sites I → Z) (f : l.Gapped r F) :
    ∃ H : (Fin n → Bool) → ℝ, Distribution H ∧
      ∀ b c, l.experiment r pad (fun _ => true) F y b c =
        table (gauge F) (l.branch b) y * H c := by
  let T (i) (b) := law ((l.groups F).1 i) b ((l.groups y).1 i)
  let S (i) := atom (tag (T i false) (T i true))
  refine ⟨fun c => ∏ i, S i (c i),prod_dist (fun _ => atom_dist _),fun b c => ?_⟩
  have t (j) : rear pad ((l.groups (fun _ => true)).2 j)
      ((l.groups F).2 j) ((l.groups y).2 j) =
        Complex.normSq (residue ((l.groups F).2 j) ((l.groups y).2 j)) := by
    rw [Complex.normSq_eq_norm_sq,sq]
    exact rear_end _ _ _
  have a (i) : partialCut r pad ((l.groups (fun _ => true)).1 i)
      ((l.groups F).1 i) ((l.groups y).1 i) b (c i) = T i b * S i (c i) := by
    change partialCut r pad (fun _ => true) _ _ _ _ = _
    simp only [partialCut,marginal,final_segment,sum_singleton,cut,if_pos (f.2 i _)]
    cases b <;> rfl
  simp only [experiment,a,t,table,l.factor,Complex.normSq_mul,map_prod,prod_mul_distrib,T,law]
  rw [mul_right_comm]

assert_kernel_only Layout.experiment_start
assert_kernel_only Layout.experiment_end

end
end TetraStereo.Clar.Hidden
