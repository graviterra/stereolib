import TetraStereo.Engine.RingRotorSplitCaptureMolecule

/-! # A Borel certificate that retained cells account for every distinct velocity zero -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
local instance certificateSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance certificateBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def valid (b d : ℝ) (a : Fin (k+1) → ℝ) :=
  (∀ i, a i ∈ Icc b d) ∧ ∀ i : Fin k, a i.castSucc < a i.succ

def disagreements (a : Fin (k+1) → ℝ) (x : ℝ) (g : C(ℝ,ℝ)) :=
  Finset.univ.filter fun i => g (leftProbes a x i) * g (rightProbes a x i) < 0

def accounts (k : ℕ) (b d x : ℝ) (p : Packet) (g : C(ℝ,ℝ)) :=
  valid b d (dividersOf k b d p) ∧
  Mesh.roots g (b*x) (d*x) ≤ ((disagreements (dividersOf k b d p) x g).card : ℝ≥0∞)

theorem accounts_meas (k : ℕ) (b d x : ℝ) :
    MeasurableSet {z : Packet × C(ℝ,ℝ) | accounts k b d x z.1 z.2} := by
  let A (z : Packet × C(ℝ,ℝ)) := dividersOf k b d z.1
  have hm (i) : Measurable fun z => A z i :=
    (measurable_pi_apply i).comp ((continuous_dividers k b d).measurable.comp measurable_fst)
  have hv : MeasurableSet {z | valid b d (A z)} := by
    simp only [valid,setOf_and,setOf_forall]
    exact (MeasurableSet.iInter fun i => (hm i) measurableSet_Icc).inter
      (MeasurableSet.iInter fun i => measurableSet_lt (hm _) (hm _))
  have hc : Measurable (fun z => ((disagreements (A z) x z.2).card : ℝ≥0∞)) := by
    simp only [disagreements,← Finset.sum_boole]
    refine Finset.measurable_fun_sum _ (fun i _ => Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_lt ((continuous_eval.measurable.comp
      (measurable_snd.prodMk ((hm i.castSucc).mul_const x))).mul
      (continuous_eval.measurable.comp (measurable_snd.prodMk ((hm i.succ).mul_const x)))) measurable_const
  exact hv.inter (measurableSet_le ((Mesh.roots_measurable _ _).comp measurable_snd) hc)

def incomplete (b d x : ℝ) (p : Packet) (g : C(ℝ,ℝ)) := ¬ accounts p.1 b d x p g

theorem incomplete_meas (b d x : ℝ) :
    MeasurableSet {z : Packet × C(ℝ,ℝ) | incomplete b d x z.1 z.2} := by
  have hm : MeasurableSet {z : ℕ × Packet × C(ℝ,ℝ) | accounts z.1 b d x z.2.1 z.2.2} := by
    rw [measurableSet_setOf]
    exact measurable_from_prod_countable_right fun n => measurableSet_setOf.mp (accounts_meas n b d x)
  exact (hm.preimage (measurable_fst.fst.prodMk measurable_id)).compl

assert_kernel_only incomplete_meas
end TetraStereo.Engine.RingSaddle.Vary.Anchor
