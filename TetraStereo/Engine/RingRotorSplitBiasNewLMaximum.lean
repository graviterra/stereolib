import TetraStereo.Engine.RingRotorSplitBiasNewLMarks

/-! # The final orientation and the first visit to the maximum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

/-- The first orientation is fair, so one may generate the final orientation
independently and reconstruct all signs from the reverse list of changes. -/
def oriented (j : ℕ) := (record j).prod (stepLaw 0)

def high (x : Record × Outcome) : ℝ := if x.2.1 then finish x.1 else earlier x.1
def predictHigh (j : ℕ) (x : Record × Outcome) :=
  forecast j x.1 + unitTime j * changed x.2

theorem high_projection (hj : 1 ≤ i) (φ : Bool → List Bool → ℝ) :
    Mean (oriented i)
      (fun x => φ x.2.1 x.1.2.2 * (high x - predictHigh i x)) 0 := by
  have h := (marked hj (φ true)).2.1
  have k := (marked hj (φ false)).2.2
  apply ((h.pair (mean_change 0)).add (k.pair (stay 0))).transfer
  · intro x
    unfold high predictHigh changed latestError pastError
    cases x.2.1 <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring
  ring

theorem high_spread (H : Table) (hi : 1 ≤ i) :
    spread (oriented i) high =
      (H.v i+H.t i^2+H.w i)/2-((H.t i+H.u i)/2)^2 := by
  have h := stats H hi
  have hm : Mean (oriented i) high ((H.t i+H.u i)/2) := by
    apply ((h.done.pair (mean_change 0)).add (h.old.pair (stay 0))).transfer
    · intro x
      unfold high changed
      cases x.2.1 <;> simp
    norm_num [chance]; ring
  have hs : Mean (oriented i) (fun x => high x^2) ((H.v i+H.t i^2+H.w i)/2) := by
    apply ((h.done_sq.pair (mean_change 0)).add (h.old_sq.pair (stay 0))).transfer
    · intro x
      unfold high changed
      cases x.2.1 <;> simp
    norm_num [chance]; ring
  rw [spread,hm.2,hs.2]

theorem high_pred_spread (H : Table) (hi : 1 ≤ i) :
    spread (oriented i) (predictHigh i) = H.q i+unitTime i^2/4 := by
  have h := stats H hi
  have hm : Mean (oriented i) (predictHigh i) (H.u i+unitTime i*chance 0) :=
    (h.pred.left (stepLaw 0)).add (((mean_change 0).scale (unitTime i)).right (record i))
  have hs : Mean (oriented i) (fun x => predictHigh i x^2)
      (H.q i+H.u i^2 + 2*unitTime i*(H.u i*chance 0) + unitTime i^2*chance 0) := by
    apply (((h.pred_sq.left (stepLaw 0)).add ((h.pred.pair (mean_change 0)).scale
      (2*unitTime i))).add (((mean_change 0).scale (unitTime i^2)).right (record i))).transfer _ rfl
    intro x
    unfold predictHigh changed
    split <;> ring
  rw [spread,hm.2,hs.2]
  norm_num [chance]
  ring

assert_kernel_only high_projection
assert_kernel_only high_spread
assert_kernel_only high_pred_spread
end TetraStereo.Engine.RingSaddle.Lattice.Walk
