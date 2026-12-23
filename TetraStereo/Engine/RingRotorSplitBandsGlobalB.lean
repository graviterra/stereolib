import TetraStereo.Engine.RingRotorSplitBandsTraversal

/-! # Global control for every positive threshold strictly below one half -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

variable {A : Finset ℝ} {u : ℝ → Bool} {δ ε : ℝ}

theorem supported_away (ha : 0 < α) (ht : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (hd : 0 < d) (hδ : 0 < δ)
    (hq : ∀ z ∈ Icc a b, z ∉ A → SteadyAt f z) :
    ∀ᶠ n in atTop, Supported (response ha S N n) A (L n) a b δ d := by
  let U := ⋃ i : A, Ioo ((i:ℝ)-δ) ((i:ℝ)+δ)
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  have hc : IsCompact (Icc a b \ U) := isCompact_Icc.diff ho
  have hh : ∀ z ∈ Icc a b \ U, SteadyAt f z := by
    intro z hz
    refine hq z hz.1 (fun he => hz.2 ?_)
    exact mem_iUnion.mpr ⟨⟨z,he⟩,sub_lt_self _ hδ,lt_add_of_pos_right _ hδ⟩
  filter_upwards [compact_excludes ha ht hf hN hd hc hh] with n hn
  intro w hw he
  have hp := ht.scale n
  have hmem : w/L n ∈ U := by
    by_contra hn'
    apply hn (w/L n) ⟨⟨(le_div_iff₀ hp).mpr hw.1,(div_le_iff₀ hp).mpr hw.2⟩,hn'⟩
    rwa [div_mul_cancel₀ _ hp.ne']
  obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
  exact ⟨i,(lt_div_iff₀ hp).mp hi.1,(div_lt_iff₀ hp).mp hi.2⟩

def Profiles (K : ℕ → Curve) (A : Finset ℝ) (u : ℝ → Bool)
    (L : ℕ → ℝ) (a b : ℝ) (R : ℕ → A → ℝ) :=
  (∀ i : A, ∀ j : ℕ, ∀ l h : ℝ,
    TendstoUniformlyOn (fun n => iteratedDeriv j (fun x => slope (K n) (R n i+x)))
      (iteratedDeriv j (oriented (u i) 0)) atTop (Icc l h)) ∧
  ∃ δ : ℝ, Spacing A a b δ ∧ ∀ d : ℝ, 0 < d → d < 1/2 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, Traversal (K n) A u (L n) a b δ d ε (R n)

theorem profiles (ha : 0 < α) (ht : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (hh : ∀ i : A, (i:ℝ) ∈ Ioo a b ∧ SignedTurn f i (u i))
    (hq : ∀ z ∈ Icc a b, z ∉ A → SteadyAt f z)
    {R : ℕ → A → ℝ} (hr : ∀ i : A, Tendsto (fun n => R n i / L n) atTop (𝓝 (i:ℝ)))
    (hs : ∀ᶠ n in atTop, ∀ i : A, slope (response ha S N n) (R n i) = 1/2) :
    Profiles (response ha S N) A u L a b R := by
  obtain ⟨δ,hδ,hb⟩ := common_radius ha ht hf hN hh
  choose C M H using hb
  have hs' (i : A) := hs.mono (fun _ hn => hn i)
  refine ⟨fun i => (H i).derivatives (hr i) (hs' i),
    δ,hδ,fun d hd hd' ε he => ?_⟩
  have hp := eventually_all.mpr fun i => (H i).passage (hr i) (hs' i) hd hd' he
  filter_upwards [hp,supported_away ha ht hf hN hd hδ.positive hq] with n hn hc
  exact traversal_of_supported hδ (ht.scale n) hd' hc hn

assert_kernel_only profiles
end TetraStereo.Engine.RingSaddle.Profile.Block
