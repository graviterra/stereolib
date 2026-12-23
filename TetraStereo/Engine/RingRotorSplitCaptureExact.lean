import TetraStereo.Engine.RingRotorSplitCapturePattern

/-! # Every proposed subset of the true-velocity crossings has its own exact limiting mass -/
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

open Launch (Bath)

/-- The complete list of distinct zeros in the open interval consists
of one interior zero in each selected cell and no other points. -/
def realizes (z : ℝ → ℝ) (b d : ℝ) (a : Fin (k+1) → ℝ) (x : ℝ) (A : Finset (Fin k)) :=
  ∃ p : Fin k → ℝ,
    (∀ i ∈ A, p i ∈ Ioo (leftProbes a x i) (rightProbes a x i) ∧ z (p i) = 0) ∧
    Set.InjOn p A ∧
    ∀ y ∈ Ioo (b*x) (d*x), z y = 0 → ∃ i ∈ A, p i = y

theorem realize_subset {z : ℝ → ℝ} {x : ℝ} {A D : Finset (Fin k)}
    (hp : ScoreCurve.Probes (b*x) (d*x) (leftProbes a x) (rightProbes a x))
    (hA : realizes z b d a x A) (hD : realizes z b d a x D) : A ⊆ D := by
  obtain ⟨p,ha,_⟩ := hA
  obtain ⟨q,hd,_,hall⟩ := hD
  intro i hi
  obtain ⟨j,hj,he⟩ := hall (p i) (hp.inside i (ha i hi).1) (ha i hi).2
  have hh : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (hp.apart hn) (ha i hi).1 (he ▸ (hd j hj).1)
  exact hh.symm ▸ hj

theorem Partition.bijection (H : Partition f b d a) {x : ℝ} (hx : 0 < x)
    {M : Option ℕ} (hm : covers 1 M) (X : ℕ → ℝ) (ω : Bath) (A : Finset (Fin k))
    (hg : (actual ha X hm).covered (b*x) (d*x) (leftProbes a x) (rightProbes a x) ω) :
    realizes (fun t => trajectory ha X M t ω) b d a x A ↔
      (actual ha X hm).opposite (leftProbes a x) (rightProbes a x) ω = A := by
  have hD : realizes (fun t => trajectory ha X M t ω) b d a x
      ((actual ha X hm).opposite (leftProbes a x) (rightProbes a x) ω) := hg
  exact ⟨fun hA => Finset.Subset.antisymm (realize_subset (H.probes hx) hD hA)
    (realize_subset (H.probes hx) hA hD),fun h => h ▸ hD⟩

theorem same_limit {P : ℕ → Measure Bath} [∀ n, IsProbabilityMeasure (P n)]
    {A D G : ℕ → Set Bath} {x : ℝ}
    (he : ∀ n, ∀ w ∈ G n, w ∈ A n ↔ w ∈ D n)
    (hg : Tendsto (fun n => (P n).real (G n)ᶜ) atTop (𝓝 0))
    (hd : Tendsto (fun n => (P n).real (D n)) atTop (𝓝 x)) :
    Tendsto (fun n => (P n).real (A n)) atTop (𝓝 x) := by
  have hl := hd.sub hg
  have hr := hd.add hg
  rw [sub_zero] at hl
  rw [add_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr (fun n => ?_) (fun n => ?_)
  · rw [sub_le_iff_le_add]
    refine (measureReal_mono (show D n ⊆ A n ∪ (G n)ᶜ from ?_)).trans (measureReal_union_le _ _)
    intro w hw
    exact or_iff_not_imp_right.mpr fun h => (he n w (not_not.mp h)).mpr hw
  · refine (measureReal_mono (show A n ⊆ D n ∪ (G n)ᶜ from ?_)).trans (measureReal_union_le _ _)
    intro w hw
    exact or_iff_not_imp_right.mpr fun h => (he n w (not_not.mp h)).mp hw

include hn in
theorem Partition.zero_pattern (H : Partition f b d a) (h : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) (hd : b < d) (hs : strictOn f b d)
    (A : Finset (Fin k)) :
    Tendsto (fun n => (source (N n)).real {ω |
      realizes (fun t => trajectory ha (S n) (N n) t ω) b d a (L n) A})
      atTop (𝓝 ((1/2:ℝ)^k)) := by
  exact same_limit (G := fun n => {ω | (actual ha (S n) (hn n)).covered
      (b*L n) (d*L n) (leftProbes a (L n)) (rightProbes a (L n)) ω})
    (fun n w => H.bijection ha (h.scale n) (hn n) (S n) w A)
    (H.capture ha hn h hf hN hd hs) (H.fair ha hn h hf hN A)

assert_kernel_only Partition.zero_pattern
end TetraStereo.Engine.RingSaddle.Vary.Anchor
