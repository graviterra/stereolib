import TetraStereo.Gaussian.ProbeHeight
import TetraStereo.Gaussian.HatArithmeticSpectrum
import TetraStereo.Gaussian.HatArithmeticGaussian

/-!
# Graviterra — exact ambiguity radius at every prescribed rank

An integral power of two with stage exponent floor(N r) has kernel
of rank r. This single label is at distance 1/2 from every image of
the probe, simultaneously for every arithmetic projective code in
the same model. In particular the threshold stays sharp when the
corrupted observation must itself have rank 1/2.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Hat.Arithmetic Function

variable {S : System} {K : Type} [Field K]
  {ρ : RatFunc K →+* AddMonoid.End (Space S)} {X : Set (Space S)}

theorem Code.lower_bound (c : Code ρ X) {Y : Set (Space S)} (hy : Hat.Single Y) :
    ∃ a, a ≠ 0 ∧ 1/2 ≤ dist (ρ a '' X) Y := by
  by_cases e : 1/2 ≤ dist (ρ RatFunc.X '' X) Y
  · exact ⟨RatFunc.X,RatFunc.X_ne_zero,e⟩
  exact ⟨1,one_ne_zero,le_of_not_gt fun h =>
    different (c.unique RatFunc.X_ne_zero one_ne_zero hy (lt_of_not_ge e) h)⟩

def CenterAt (S : System) (r : ℝ) (Y : Set (Space S)) : Prop :=
  Hat.Single Y ∧ weight Y = r ∧
    (∀ A : AddMonoid.End (Space S), Labeled A → Bijective A → A '' Y = Y) ∧
    ∀ {F : Type} [Field F] {g : RatFunc F →+* AddMonoid.End (Space S)}
      {Z : Set (Space S)}, Code g Z → ∀ a, a ≠ 0 →
      weight ((g a '' Z) ∩ Y) = r/2 ∧ dist (g a '' Z) Y = 1/2

lemma strip_weight (S : System) (b : ℕ → ℤ) :
    weight (strip S b) = value (scalarSeq S b) := by
  let B : Operators S := fun n => (b n : AddMonoid.End (S.V n))
  exact (sub_eq_iff_eq_add.mpr ((operator_nullity S B).symm.trans (add_comm _ _))).symm

theorem center_at {N : ℕ → ℕ} (d : Dyadic S N) (hn : Filter.Tendsto N (along S) Filter.atTop)
    {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) :
    CenterAt S r (strip S (interpolate N r)) := by
  have e := (strip_weight S (interpolate N r)).trans (all_values d hn h h')
  refine ⟨strip_named _ _,e,fun _ => strip_fixed _,?_⟩
  intro F _ g Z c a ha
  have w := c.strip_profile (interpolate N r) ha
  rwa [e] at w

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

def middle (r : ℝ) := strip (Shear.gaussian I u hu) (interpolate Shear.depth r)

theorem gaussian_spectrum {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) :
    CenterAt (Shear.gaussian I u hu) r (middle I u hu r) :=
  center_at (gaussian_dyadic I u hu) (depth_diverges I u hu) h h'

theorem gaussian_midpoint :
    CenterAt (Shear.gaussian I u hu) (1/2) (middle I u hu (1/2)) :=
  gaussian_spectrum I u hu (by norm_num) (by norm_num)

#print axioms Code.lower_bound
#print axioms strip_weight
#print axioms center_at
#print axioms gaussian_spectrum
#print axioms gaussian_midpoint

end Graviterra.Probe
