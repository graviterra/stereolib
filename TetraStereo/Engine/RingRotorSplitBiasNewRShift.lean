import TetraStereo.Engine.RingRotorSplitBiasNewRMarkLimit

/-! # Exact equality of recorded marked points after moving the partition -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
local instance posMeasRShift : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelRShift : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {M : Option ℕ} {R : Fin k → ℝ} {x ε : ℝ} {ω : Bath}
    {X : ℕ → ℝ} {hm : covers 1 M} {c : Fin (k+1) → ℝ}

theorem select_first {p : Fin k → ℝ} {D : Finset (Fin k)} {g : C(ℝ,ℝ)}
    (hp : ScoreCurve.Probes (b*x) (d*x) (leftProbes a x) (rightProbes a x))
    (h : ∀ i ∈ D, p i ∈ Ioo (leftProbes a x i) (rightProbes a x i) ∧ g (p i) = 0)
    (hall : ∀ y ∈ Ioo (b*x) (d*x), g y = 0 → ∃ i ∈ D, p i = y)
    (i : Fin k) (hi : i ∈ D) :
    firstZero (leftProbes a x i) (rightProbes a x i) g = p i := by
  apply firstZero_eq (h i hi).1 (h i hi).2
  intro y hy he
  obtain ⟨j,hj,hh⟩ := hall y (hp.inside i hy) he
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (hp.apart hn) hy (hh ▸ (h j hj).1)
  exact hij.symm ▸ hh

theorem shift_display (hp : ScoreCurve.Probes (b*x) (d*x) (leftProbes a x) (rightProbes a x))
    (hc : ScoreCurve.Probes (b*x) (d*x) (leftProbes c x) (rightProbes c x))
    (hg : positioned (actual ha X hm) b d a x R ε ω)
    (hh : (actual ha X hm).covered (b*x) (d*x) (leftProbes c x) (rightProbes c x) ω)
    (hw : ∀ i : Fin k, ∀ t : ℝ, |t-R i-Real.log
      (|signPanel ha X M a x ω i.castSucc / signPanel ha X M a x ω i.succ|)| < ε →
        t ∈ Ioo (leftProbes c x i) (rightProbes c x i)) :
    displayed a x R (actualPath ha X hm ω) = displayed c x R (actualPath ha X hm ω) := by
  let E := actual ha X hm
  let g := actualPath ha X hm ω
  let D := E.opposite (leftProbes a x) (rightProbes a x) ω
  let F := E.opposite (leftProbes c x) (rightProbes c x) ω
  obtain ⟨p,ht,hj,hu⟩ := hg
  have hx (i) (hi : i ∈ D) :
      p i ∈ Ioo (leftProbes a x i) (rightProbes a x i) ∧ g (p i) = 0 :=
    ⟨(ht i hi).1,(ht i hi).2.1⟩
  have hy (i) (hi : i ∈ D) :
      p i ∈ Ioo (leftProbes c x i) (rightProbes c x i) ∧ g (p i) = 0 :=
    ⟨hw _ _ (ht i hi).2.2,(ht i hi).2.1⟩
  have hD : realizes g b d c x D := ⟨p,hy,hj,hu⟩
  have hF : realizes g b d c x F := hh
  have he : D = F := Finset.Subset.antisymm
    (realize_subset hc hD hF) (realize_subset hc hF hD)
  funext i
  have hd (u : Fin (k+1) → ℝ) :
      i ∈ E.opposite (leftProbes u x) (rightProbes u x) ω ↔
        g (leftProbes u x i) * g (rightProbes u x i) < 0 :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  change displayed a x R g i = displayed c x R g i
  unfold displayed
  by_cases hi : i ∈ D
  · simp only [if_pos ((hd a).mp hi), if_pos ((hd c).mp (show i ∈ F from he ▸ hi)),
      select_first hp hx hu i hi,select_first hc hy hu i hi]
  simp only [if_neg (mt (hd a).mpr hi),if_neg (mt (hd c).mpr (show i ∉ F from he ▸ hi))]

assert_kernel_only shift_display
end TetraStereo.Engine.RingSaddle.Vary.Anchor
