import TetraStereo.Combinatorics.UniversalEnergyComponentCountStages
import TetraStereo.Combinatorics.UniversalEnergyComponentCountUnion
import TetraStereo.Combinatorics.UniversalEnergyReal

/-!
# Uniformly many path classes without compactness

A finite choice of representatives from distinct path classes would
be captured together by a single compact stage. Its distinct classes
are bounded there by scalar local minimum values. No claim is made
that a particular path is contained in a single sign-margin stage.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.ComponentCount
open Set Metric

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  (xs : List α) (F : Formula (α ⊕ β))

def ballF : Formula (α ⊕ (β ⊕ (α ⊕ Unit))) :=
  .and (fibreF F Sum.inl)
    (Scale.ltF xs Sum.inl (fun i => .inr (.inr (.inl i))) (.var (.inr (.inr (.inr ())))))

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem compact_joined (b : β → ℝ) (hc : IsCompact (fibre F b))
    (x y : fibre F b) (h : x ∈ connectedComponent y) : Joined x y := by
  have small := smallConnected_of_goodBall hc (Param.good_fibre xs F full b)
  have sub := (isPreconnected_connectedComponent (x := y)).image (Subtype.val : fibre F b → α → ℝ)
    continuous_subtype_val.continuousOn
  obtain ⟨γ,hγ⟩ := small.path_near hc.isClosed
    (show Subtype.val '' connectedComponent y ⊆ fibre F b from by
      rintro _ ⟨z,_,rfl⟩; exact z.property)
    sub (mem_image_of_mem _ h) (mem_image_of_mem _ mem_connectedComponent) one_pos
  exact (joinedIn_iff_joined x.property y.property).mp ⟨γ,fun t => (hγ t).1⟩

theorem finite_paths (b : β → ℝ) :
    Finite (ZerothHomotopy (fibre F b)) ∧
    Nat.card (ZerothHomotopy (fibre F b)) ≤ fibreBound xs (stageF xs F) :=
  union_paths (stage_mono xs F b) (stage_cover xs F b)
    (fun n => fibreBound_spec xs _ full _ (stage_compact xs F b full n))
    (fun n => compact_joined xs _ full _ (stage_compact xs F b full n))

omit [DecidableEq α] [DecidableEq β] in
theorem ball_fibre (b : β → ℝ) (z : α → ℝ) {r : ℝ} (hr : 0 < r) :
    fibre F b ∩ ball z r =
      fibre (ballF xs F) (Sum.elim b (Sum.elim z (fun _ => r))) := by
  ext x
  let t := Sum.elim b (Sum.elim z (fun _ : Unit => r))
  change x ∈ fibre F b ∧ x ∈ ball z r ↔ (ballF xs F).Holds (Sum.elim x t)
  rw [ballF,Formula.Holds,fibreF_iff,Scale.ltF_iff _ full _ _
    (Expr.var (Sum.inr (Sum.inr (Sum.inr ())))) (Sum.elim x t) hr,mem_ball]
  rfl

theorem finite_balls (b : β → ℝ) (z : α → ℝ) {r : ℝ} (hr : 0 < r) :
    Finite (ZerothHomotopy (fibre F b ∩ ball z r : Set (α → ℝ))) := by
  rw [ball_fibre xs F full b z hr]
  exact (finite_paths xs _ full _).1

assert_kernel_only compact_joined
assert_kernel_only finite_paths
assert_kernel_only finite_balls
end TetraStereo.Combinatorics.Universal.Energy.ComponentCount
