import TetraStereo.Engine.RingRotorSplitProfilesPaired

/-! # Simultaneous accuracy at all roots, including the empty list -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

variable {A : Finset ℝ} {u : ℝ → Bool} {δ ε : ℝ}


def Accurate (K : Curve) (l h : ℝ) (j : ℕ) (p q ε : ℝ) :=
  ∀ x ∈ roots K l h, ∀ t ∈ Icc p q,
    |iteratedDeriv j (fun y => slope K (x+y)) t -
      iteratedDeriv j (oriented (ascending K x) 0) t| < ε

theorem Profiles.accurate {R : ℕ → A → ℝ} (H : Profiles K A u L a b R)
    (hp : ∀ n, 0 < L n)
    (hs : ∀ᶠ n in atTop, StrictMono (R n) ∧ roots (K n) (a*L n) (b*L n) = Set.range (R n) ∧
      ∀ i : A, SignedRoot (K n) (u i) (R n i))
    (j : ℕ) (p q : ℝ) (hd : 0 < d) (hd' : d < 1/2) (he : 0 < ε) :
    ∀ᶠ n in atTop, Accurate (K n) (a*L n) (b*L n) j p q ε ∧
      Paired (K n) (a*L n) (b*L n) d ε := by
  obtain ⟨h,δ,hδ,hv⟩ := H
  have ha := eventually_all.mpr fun i => Metric.tendstoUniformlyOn_iff.mp (h i j p q) ε he
  filter_upwards [ha,hv d hd hd' ε he,hs] with n hn ht hs
  refine ⟨?_,ht.paired hδ (hp n) hs.1 hs.2.1 hs.2.2⟩
  intro x hx t ht
  rw [hs.2.1] at hx
  obtain ⟨i,rfl⟩ := hx
  rw [(hs.2.2 i).ascending_eq]
  simpa only [Real.dist_eq,abs_sub_comm] using hn i t ht

assert_kernel_only Profiles.accurate
end TetraStereo.Engine.RingSaddle.Profile.Block
