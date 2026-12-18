import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteRefine

/-! # Completing the future measurement arbitrarily preserves the current score -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F G : Site → Z → Bra} {h : List Mask} {A B T : Mask}

def debt (h : List Mask) (u : Rays) :=
  saved h u - defect - (h.length:ℝ)*count * |probe u (curr h)|

theorem debt_change (g : Nested h) {u v : Rays} (w : ∀ i ∈ curr h, u i = v i) :
    debt h u = debt h v := by
  have p : probe u (curr h) = probe v (curr h) := by
    apply congrArg D
    funext i
    by_cases a : i ∈ curr h
    · simp only [a,if_true,w i a]
    simp only [a,if_false]
  rw [debt,debt,p,saved_change g w]

theorem score_view (g : Nested h) (pad : Z) (y : Site → Z) :
    score pad h F y =
      (1+2*tilt^2)*(∑ z ∈ Batch.segment pad (labels (curr h)) y, middle F z) +
      exchange * ((∑ z ∈ Batch.segment pad (labels (curr h)) y, prior F z) *
        debt h (viewRay F y)) := by
  rw [score,sum_mul,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun z p => ?_
  have t : report pad (labels (curr h)) z = y := (mem_filter.mp p).2
  have e (i) (a : i ∈ curr h) : viewRay F z i = viewRay F y i := by
    have v : z i = y i := by simpa only [report,(labels_mem _ _).mpr a,if_true] using congrFun t i
    simp only [viewRay,v]
  rw [←debt_change g e,potential,debt,masked]
  ring

theorem score_change (g : Nested h) (pad : Z) (y : Site → Z)
    (f : ∀ i, Frame (F i)) (t : ∀ i, Frame (G i)) (s : ∀ i ∈ curr h, G i = F i) :
    score pad h G y = score pad h F y := by
  let r : Batch.Plan Site Z := ⟨pad,labels (curr h),F,fun _ => G⟩
  have v : r.Valid := ⟨f,fun _ => t,fun _ i a => s i ((labels_mem _ _).mp a)⟩
  let E := Batch.segment pad (labels (curr h)) y
  have e (b) : (∑ z ∈ E, law G b z) = ∑ z ∈ E, law F b z := by
    have k (H : Site → Z → Bra) (z) :
        law H b z = Complex.normSq (synthesis H selected (fun i => coefficient b i.1) z) := by
      rw [law,observed_sum]
      rfl
    simp only [k]
    exact v.synthesis_mass y _ _
  have p : (∑ z ∈ E, prior G z) = ∑ z ∈ E, prior F z := v.prior_preserved y
  have a : debt h (viewRay G y) = debt h (viewRay F y) :=
    debt_change g (fun i h => by simp only [viewRay,s i h])
  unfold E at p e
  simp only [score_view g,middle,←sum_div,sum_add_distrib,p,e,a]

assert_kernel_only score_change

end
end TetraStereo.Clar.Affinity.Route
