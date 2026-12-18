import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteUniform

/-! # A local potential for arbitrary cross-tile feedback -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F G : Site → Z → Bra} {h : List Mask} {A B T : Mask}

/-- Histories list cumulative masks, most recent first. -/
def curr (h : List Mask) : Mask := h.headD ∅

def Nested : List Mask → Prop
  | [] => True
  | A::h => Nested h ∧ curr h ⊆ A

def saved : List Mask → Rays → ℝ
  | [], _ => 0
  | A::h, u => saved h u + charge (curr h) A u

def labels (A : Mask) (i : Site) := decide (i ∈ A)
theorem labels_mem (A : Mask) (i) : labels A i = true ↔ i ∈ A := by simp [labels]

def middle (F : Site → Z → Bra) (z : Site → Z) : ℝ := (law F false z + law F true z)/2

/-- The endpoint debt pays for at most one full set of partial moments
per round. The exchange coefficient matches the visibility inequality. -/
def potential (h : List Mask) (F : Site → Z → Bra) (z : Site → Z) :=
  (1+2*tilt^2)*middle F z + exchange *
    (prior F z * (saved h (viewRay F z) - defect) -
      (h.length:ℝ)*count * masked (curr h) F z)

def score (pad : Z) (h : List Mask) (F : Site → Z → Bra) (y : Site → Z) :=
  ∑ z ∈ Batch.segment pad (labels (curr h)) y, potential h F z

def Good (F : Site → Z → Bra) := ∀ z, Narrow (viewRay F z)

theorem saved_change (g : Nested h) {u v : Rays} (w : ∀ i ∈ curr h, u i = v i) :
    saved h u = saved h v := by
  induction h with
  | nil => rfl
  | cons A h ih =>
    rw [saved,saved,ih g.1 (fun i p => w i (g.2 p))]
    congr 1
    refine sum_congr rfl fun T _ => ?_
    by_cases e : curr h ⊆ T ∧ T ⊆ A
    · rw [if_pos e,if_pos e]
      congr 1
      apply congrArg D
      funext i
      by_cases t : i ∈ T
      · simp only [t,if_true,w i (e.2 t)]
      simp only [t,if_false]
    rw [if_neg e,if_neg e]

theorem score_root (pad : Z) (f : ∀ i, Frame (F i)) :
    score pad [] F (fun _ => pad) ≤ bound := by
  have m : ∑ z, middle F z = 1 := by
    simp only [middle,←sum_div,sum_add_distrib,law_total f]
    norm_num
  have e : Batch.segment pad (labels (curr [])) (fun _ => pad) = univ := by
    ext z; simp [Batch.segment,curr]
    funext i; simp [report,labels]
  simp only [score,e,potential,List.length_nil,Nat.cast_zero,zero_mul,sub_zero,
    saved,zero_sub,mul_neg,sum_add_distrib,←mul_sum,sum_neg_distrib,←sum_mul,
    m,prior_unit f,one_mul,mul_one]
  rw [←sub_eq_add_neg]
  exact le_max_right _ _

assert_kernel_only saved_change
assert_kernel_only score_root

end
end TetraStereo.Clar.Affinity.Route
