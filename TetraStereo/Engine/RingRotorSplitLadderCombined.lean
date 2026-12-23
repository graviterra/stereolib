import TetraStereo.Engine.RingRotorSplitLadderBoth

/-! # The marked switching process and the finite or infinite conditional crossing mean
This is weak convergence of a random conditional mean with the roots.
No uniform integrability across clocks is needed. -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance totalSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance totalBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open scoped ENNReal
theorem Process.crossings_law
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b < d) (u : ℝ) :
    ∃ Q : ProbabilityMeasure (Packet × ℝ≥0∞),
      (Q : Measure _) = ν.map (fun ω =>
        (marks (track B ω) b d,halfCount (marks (track B ω) b d))) ∧
      ∃ R : ℕ → ProbabilityMeasure (Packet × ℝ≥0∞),
      (∀ n, (R n : Measure _) = μ.map (fun ω =>
        (measuredPacket ha (L n) b d (N n) (X n ω),
         expectedTotal ha (N n) (SplitExit.walk (X n ω)) (b*L n) (d*L n) u))) ∧
      Tendsto R atTop (𝓝 Q) := by
  have hw (n i) : Measurable (fun ω => SplitExit.walk (X n ω) i) := by
    induction i with
    | zero => simp [SplitExit.walk,SplitExit.word]
    | succ i ih =>
      simp_rw [SplitExit.walk_step]
      exact ih.add (hX n i)
  have hc (n) : Covers 1 (N n) := by
    cases he : N n with
    | none => trivial
    | some j => exact hp n j he
  have hx (n) := (measuredPacket_meas (μ := μ) ha (n := N n) (hc n)
    (hX n) (hs n) hd.le).prodMk (total_meas ha (hp n) (hw n)
      (mul_lt_mul_of_pos_right hd (hs n)) u).aemeasurable
  have hy := H.marks_meas hd.le (H.strict_tables hb hd)
  have hy' := hy.prodMk (halfCount_meas.comp_aemeasurable hy)
  refine ⟨⟨_,Measure.isProbabilityMeasure_map hy'⟩,rfl,
    fun n => ⟨_,Measure.isProbabilityMeasure_map (hx n)⟩,fun _ => rfl,?_⟩
  apply mapping_laws hm hm' hLaw hx hy'
  filter_upwards [H.strict_tables hb hd,hz] with ω ht he
  intro r hr w hw'
  have h := on_nodes (f := track B ω) hu hv hl hs hr he hw'
  have hn' : Long (N ∘ r) (L ∘ r) v := fun T hT => hr.eventually (hn _ hT)
  exact (strictOn.transfer ht ha h (H.continuous ω) hn' hd.le).2.prodMk_nhds
    (strictOn.total_limit ht ha h (H.continuous ω) hn' hd u)

assert_kernel_only Process.crossings_law
end TetraStereo.Engine.RingSaddle.Wiener
