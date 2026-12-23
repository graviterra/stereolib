import TetraStereo.Engine.RingRotorSplitBiasNewRMatch
import TetraStereo.Engine.RingRotorSplitCaptureBorel

/-! # Measurable extraction of the unique score zero on each retained interval -/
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
local instance posMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def firstZero (l r : ℝ) (g : C(ℝ,ℝ)) := sInf (insert r {t | t ∈ Ioo l r ∧ g t = 0})

theorem firstZero_meas (l r : ℝ) : Measurable (firstZero l r) := by
  apply measurable_of_Iio
  intro u
  have he (g : C(ℝ,ℝ)) : firstZero l r g < u ↔ r < u ∨ 0 < Mesh.roots g l (min r u) := by
    have hb : BddBelow (insert r {t | t ∈ Ioo l r ∧ g t = 0}) := by
      refine ⟨min l r,?_⟩
      rintro y (rfl | ⟨hy,_⟩)
      · exact min_le_right _ _
      exact (min_le_left _ _).trans hy.1.le
    rw [firstZero,csInf_lt_iff hb ⟨_,Or.inl rfl⟩]
    simp only [Mesh.roots,lt_iSup_iff]
    constructor
    · rintro ⟨y,(rfl | ⟨hy,he⟩),hu⟩
      · exact Or.inl hu
      exact Or.inr ⟨{y},by simp [hy.1,hy.2,hu,he],by simp⟩
    rintro (hu | ⟨A,hA,hc⟩)
    · exact ⟨_,Or.inl rfl,hu⟩
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < A.card by exact_mod_cast hc)
    obtain ⟨⟨hl,hr⟩,he⟩ := hA y hy
    exact ⟨y,Or.inr ⟨⟨hl,(lt_min_iff.mp hr).1⟩,he⟩,(lt_min_iff.mp hr).2⟩
  simp only [preimage,mem_Iio,he,setOf_or]
  exact (MeasurableSet.const _).union
    (measurableSet_lt measurable_const (Mesh.roots_measurable l (min r u)))

theorem firstZero_eq {l r t : ℝ} {g : C(ℝ,ℝ)} (ht : t ∈ Ioo l r) (he : g t = 0)
    (hu : ∀ x ∈ Ioo l r, g x = 0 → t = x) : firstZero l r g = t := by
  apply IsLeast.csInf_eq
  refine ⟨Or.inr ⟨ht,he⟩,?_⟩
  rintro x (rfl | ⟨hx,hx'⟩)
  · exact ht.2.le
  exact (hu x hx hx').le

variable {M : Option ℕ} {R : Fin k → ℝ} {x ε : ℝ} {ω : Bath}
    {X : ℕ → ℝ} {hm : covers 1 M}

theorem measured_offset (hp : ScoreCurve.Probes (b*x) (d*x) (leftProbes a x) (rightProbes a x))
    (hg : positioned (actual ha X hm) b d a x R ε ω) (i : Fin k)
    (hi : trajectory ha X M (leftProbes a x i) ω * trajectory ha X M (rightProbes a x i) ω < 0) :
    |firstZero (leftProbes a x i) (rightProbes a x i) (actualPath ha X hm ω) - R i -
      Real.log (|trajectory ha X M (leftProbes a x i) ω / trajectory ha X M (rightProbes a x i) ω|)| < ε := by
  obtain ⟨p,hp',_,hall⟩ := hg
  obtain ⟨hl,hz,hg⟩ := hp' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  rw [firstZero_eq hl hz]
  · exact hg
  intro y hy he
  obtain ⟨j,hj,hh⟩ := hall y (hp.inside i hy) he
  have hij : i = j := by
    by_contra h
    exact Set.disjoint_left.mp (hp.apart h) hy (hh ▸ (hp' j hj).1)
  exact hij.symm ▸ hh

assert_kernel_only firstZero_meas
assert_kernel_only measured_offset
end TetraStereo.Engine.RingSaddle.Vary.Anchor
