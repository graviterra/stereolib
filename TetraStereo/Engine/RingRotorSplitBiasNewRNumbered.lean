import TetraStereo.Engine.RingRotorSplitBiasNewRIndex

/-! # Enumerating all actual roots and matching the shared probes -/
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

/-- A simultaneous enumeration of the actual, simple, directionally
marked half-response roots by their limiting turns. -/
structure Centers (ha : 0 < α) (S : ℕ → ℕ → ℝ) (N : ℕ → Option ℕ)
    (L : ℕ → ℝ) (f : ℝ → ℝ) (b d : ℝ) (R : ℕ → Fin (marks f b d).1 → ℝ) : Prop where
  limit : ∀ i, Tendsto (fun n => R n i/L n) atTop (𝓝 (numbered f b d i))
  exact : ∀ᶠ n in atTop, StrictMono (R n) ∧
    roots (response ha S N n) (b*L n) (d*L n) = Set.range (R n) ∧
    ∀ i, SignedRoot (response ha S N n) (rising f (numbered f b d i)) (R n i)

theorem centers (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) :
    ∃ R, Centers ha S N L f b d R := by
  obtain ⟨h₁,h₂⟩ := true_turns hs
  obtain ⟨_,ρ,hρ,he⟩ := ordered_roots ha h hf hN (turnSetList f b d) (rising f) hd.le h₁ h₂
  let F := indices f b d
  refine ⟨fun n => ρ n ∘ F,fun i => hρ (F i),?_⟩
  filter_upwards [he] with n hn
  refine ⟨hn.1.comp F.strictMono,hn.2.1.trans ?_,fun i => hn.2.2 (F i)⟩
  exact (F.surjective.range_comp (ρ n)).symm

variable {R : ℕ → Fin (marks f b d).1 → ℝ}
theorem Centers.window (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (H : Centers ha S N L f b d R)
    (i : Fin (marks f b d).1) :
    let p := panelSites f b d
    Tendsto (fun n => (actual ha (S n) (hn n)).risk
      (leftProbes p (L n) i) (rightProbes p (L n) i) (R n i)) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => source (N n) ((actual ha (S n) (hn n)).bad
      (leftProbes p (L n) i) (rightProbes p (L n) i) (R n i) ε)) atTop (𝓝 0) := by
  have hw := probe_window hs i
  exact (indexed_turn hs i).2.anchor_rotation (fun n => actual ha (S n) (hn n))
    ha h hf hN (Eventually.of_forall fun _ => rfl) hw.1 hw.2 (isolated hd hs i) (H.limit i)
    (H.exact.mono fun _ h => (h.2.2 i).1)

assert_kernel_only centers
assert_kernel_only Centers.window
end TetraStereo.Engine.RingSaddle.Vary.Anchor
