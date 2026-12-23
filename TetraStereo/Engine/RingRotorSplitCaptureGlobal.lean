import TetraStereo.Engine.RingRotorSplitCaptureBracket

/-! # Simultaneous assignment of the score zeros to strict record turns -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Response.Clock
variable {Ω : Type} [MeasurableSpace Ω] {P : ℕ → Measure Ω} (E : ∀ n, ScoreCurve (P n))
  {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ} {v z α : ℝ} {up : Bool}

variable [∀ n, IsProbabilityMeasure (P n)] {b d : ℝ}
open Wiener
theorem all_turns (ha : 0 < α) (h : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v)
    (hi : ∀ᶠ n in atTop, (E n).K = tail ha (S n) 0 (N n))
    (hd : b < d) (hs : strictOn f b d) (V : ℝ → Set ℝ) (hv : ∀ x, V x ∈ 𝓝 x) :
    ∃ l r : ↥(turnSetList f b d) → ℝ,
      (∀ i, l i < (i:ℝ) ∧ (i:ℝ) < r i ∧ Ioo (l i) (r i) ⊆ V i) ∧
      ScoreCurve.Probes b d l r ∧
      (∀ i, Tendsto (fun n => (E n).covariance (l i*L n) (r i*L n)) atTop (𝓝 0)) ∧
      Tendsto (fun n => (P n).real {ω | ¬ (E n).covered (b*L n) (d*L n)
        (fun i => l i*L n) (fun i => r i*L n) ω}) atTop (𝓝 0) := by
  have ht := hs.angular_limit ha h hf hN hd.le
  obtain ⟨A,he,hA,_⟩ := hs
  have hset : turnSetList f b d = A := by simp [turnSetList,← he]
  rw [hset]
  obtain ⟨U,hU,hdis⟩ := A.finite_toSet.t2_separation
  have hV (i : A) : (V i ∩ Ioo b d ∩ U i) ∈ 𝓝 (i:ℝ) :=
    inter_mem (inter_mem (hv i) (isOpen_Ioo.mem_nhds (hA i i.2).1))
      ((hU i).2.mem_nhds (hU i).1)
  choose l r hl hr hu hc using fun i : A =>
    SignedTurn.bracket E ha h hf hN (hA i i.2).2 hi (hV i)
  have hp : ScoreCurve.Probes b d l r := by
    refine ⟨fun i => (hl i).trans (hr i),fun i x hx => (hu i hx).1.2,?_⟩
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (hdis i.property j.property (fun h => hij (Subtype.ext h)))
        (hu i hx).2 (hu j hy).2
  refine ⟨l,r,fun i => ⟨hl i,hr i,fun _ hx => (hu i hx).1.1⟩,hp,hc,?_⟩
  refine ScoreCurve.capture E _ _ _ _ (Eventually.of_forall fun n => ?_) ?_ hc
  · have hm (x a c : ℝ) : x ∈ Ioo (a*L n) (c*L n) ↔ x/L n ∈ Ioo a c :=
      and_congr (lt_div_iff₀ (h.scale n)).symm (div_lt_iff₀ (h.scale n)).symm
    refine ⟨mul_lt_mul_of_pos_right hd (h.scale n),
      fun i => mul_lt_mul_of_pos_right (hp.lt i) (h.scale n),?_,?_⟩
    · exact fun i x hx => (hm ..).mpr (hp.inside i ((hm ..).mp hx))
    · exact fun i j hij => Set.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp (hp.apart hij) ((hm ..).mp hx) ((hm ..).mp hy)
  · rw [marks,hset] at ht
    rw [Fintype.card_coe]
    exact ht.congr' (hi.mono fun n hn => by simp only [ScoreCurve.pace,hn,response])

assert_kernel_only all_turns
end TetraStereo.Engine.RingSaddle.Profile.Block
