import TetraStereo.Engine.RingRotorSplitBiasNewLExtrema

/-! # Reconstructing every range sign and conditioning on the actual sign history -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

/-- Most recent sign first. -/
def signs : ℕ → Bits → List Bool
  | 0,_ => []
  | j+1,w => (observed (j+1) w).2.1 :: signs j w

def decode (q : Bool) : List Bool → List Bool
  | [] => [q]
  | b :: bs => q :: decode (adjust b q) bs

theorem signs_eq {j : ℕ} (hj : 1 ≤ j) (w : Bits) :
    signs j w = decode (observed j w).2.1 (observed j w).1.2.2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hs : 1 ≤ j+1 := by omega
      rw [signs,ih hs,observed_next _ hs]
      have he (b q) : adjust b (adjust b q) = q := by cases b <;> cases q <;> rfl
      simp only [proceed,toggle,join,decode,he]

theorem marked_both {j : ℕ} {f : Record → ℝ}
    (hf : ∀ φ : List Bool → ℝ, Mean (record j) (fun x => φ x.2.2 * f x) 0)
    (ψ : Bool → List Bool → ℝ) :
    Mean (oriented j) (fun x => ψ x.2.1 x.1.2.2 * f x.1) 0 := by
  apply (((hf (ψ true)).pair (mean_change 0)).add ((hf (ψ false)).pair (stay 0))).transfer
  · intro x
    cases h : x.2.1 <;> simp [changed,h]
  ring

theorem Mean.pull {j : ℕ} {ψ : List Bool → ℝ} {f : State → ℝ}
    (h : Mean (oriented j) (fun x => ψ (decode x.2.1 x.1.2.2) * f x) 0)
    (hj : 1 ≤ j) :
    Mean stream (fun w => ψ (signs j w) * f (observed j w)) 0 := by
  have hm : Measurable (observed j) := measurable_fst.comp (scan_law hj).measurable
  have hf : Measurable (fun x : State => ψ (decode x.2.1 x.1.2.2) * f x) :=
    measurable_of_countable _
  rw [← (physical_identification.2 j hj),Mean,integrable_map_measure
    hf.aestronglyMeasurable hm.aemeasurable, integral_map hm.aemeasurable
      hf.aestronglyMeasurable] at h
  simp only [signs_eq hj]
  exact h

/-- Conditional means on the physical walk, tested against *any* real-valued
function of the finite list of signs, with integrability included. -/
theorem signed_projection {j : ℕ} (hj : 1 ≤ j) (ψ : List Bool → ℝ) :
    Mean stream (fun w => ψ (signs j w) * latestError j (observed j w).1) 0 ∧
    Mean stream (fun w => ψ (signs j w) * pastError j (observed j w).1) 0 ∧
    Mean stream (fun w => ψ (signs j w) * (high (observed j w) -
      predictHigh j (observed j w))) 0 := by
  let φ (b : Bool) (bs : List Bool) := ψ (decode b bs)
  exact ⟨Mean.pull (f := fun x => latestError j x.1) (ψ := ψ)
      (marked_both (f := latestError j) (j := j) (fun u => (marked hj u).2.1) φ) hj,
    Mean.pull (f := fun x => pastError j x.1) (ψ := ψ)
      (marked_both (f := pastError j) (j := j) (fun u => (marked hj u).2.2) φ) hj,
    Mean.pull (f := fun x => high x - predictHigh j x) (ψ := ψ) (high_projection hj φ) hj⟩

assert_kernel_only signs_eq
assert_kernel_only signed_projection
end TetraStereo.Engine.RingSaddle.Lattice.Walk
