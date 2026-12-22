import TetraStereo.Gaussian.ProbeObserved
import TetraStereo.Gaussian.ScalarIntrinsic

/-!
# Graviterra — one additional probe on the concrete seven-reading model

On the original 168-frame space, one fixed rational subspace of
normalized rank 1/2 distinguishes the nonzero rational functions
of the shear modulo constants. The same subspace works over both
the ordinary dyadic field and ℚ. Every physical report and every
old predicate has a constant image under the hidden units.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Gaussian Gaussian.Seven

variable {K : Type} [Field K]

def Exact {S : System} (ρ : RatFunc K →+* AddMonoid.End (Space S))
    (X : Set (Space S)) : Prop :=
  ∀ a b, a ≠ 0 → b ≠ 0 →
    let A := ρ a '' X
    let B := ρ b '' X
    (A = B ↔ ∃ c : K, a/b = RatFunc.C c) ∧
    weight A = 1/2 ∧ weight B = 1/2 ∧
    ((Same a b ∧ dist A B = 0 ∧ weight (A ∩ B) = 1/2) ∨
      (¬Same a b ∧ dist A B = 1 ∧ weight (A ∩ B) = 0 ∧ Complements A B))

theorem Code.exact_test {S : System} {ρ : RatFunc K →+* AddMonoid.End (Space S)}
    {X : Set (Space S)} (c : Code ρ X) : Exact ρ X := by
  intro a b ha hb
  refine ⟨c.recover ha hb,(c.image ha).2,(c.image hb).2,?_⟩
  by_cases h : Same a b
  · refine Or.inl ⟨h,?_,?_⟩
    · rw [c.equal ha hb h,dist_eq_zero]
    rw [c.equal ha hb h,Set.inter_self,(c.image hb).2]
  exact Or.inr ⟨h,c.separation ha hb h,by rw [(c.apart ha hb h).1,weight_zero],c.apart ha hb h⟩

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

section
variable [Module ℚ (W u hu)]

structure Findings (ρ : RatFunc K →+* AddMonoid.End (W u hu)) : Prop where
  variable_eq : ρ RatFunc.X = U u hu
  code : Code ρ (sensor Γ u hu)
  test : Exact ρ (sensor Γ u hu)
  invisible : Invisible (observed Γ u hu) ρ
  original : Invisible (bare Γ u hu) ρ
  beyond : Beyond (observed Γ u hu) ρ (sensor Γ u hu)
  reports_fixed : ∀ (B : Shear.Frames Γ) (p : Shear.Tests Γ) (J : Type) [Fintype J],
    ∀ a, a ≠ 0 →
      let P := hat (Shear.frameCut (reports B p) J u hu)
      (fun v => ρ a ∘ v) '' P = P

theorem findings {ρ : RatFunc K →+* AddMonoid.End (W u hu)} (hx : ρ RatFunc.X = U u hu)
    (co : Code ρ (sensor Γ u hu)) (h : Invisible (observed Γ u hu) ρ) :
    Findings u hu ρ := by
  refine ⟨hx,co,co.exact_test,h,?_,co.beyond h (experiment Γ u hu).old,?_⟩
  · intro J _ P hp
    exact h (bare_observed u hu hp)
  intro B p J _
  exact h (contains_reports u hu B p J)

end

theorem seven_probe :
    letI := scalars Γ u hu
    Fintype.card Γ = 168 ∧
    (∃ L : Submodule ℚ (W u hu), (L : Set (W u hu)) = sensor Γ u hu) ∧
    Hat.Single (sensor Γ u hu) ∧ weight (sensor Γ u hu) = 1/2 ∧
    Findings u hu (shearFunctions Γ u hu) ∧ Findings u hu (rationalFunctions Γ u hu) := by
  letI := scalars Γ u hu
  have c := dyadic_code Γ u hu
  have h : Invisible (observed Γ u hu) (shearFunctions Γ u hu) := old_fixed Γ u hu
  exact ⟨Binary.order,is_subspace c.named,c.named,c.half,
    findings u hu (shearFunctions_X Γ u hu) c h,
    findings u hu (rational_X Γ u hu) (rational_code Γ u hu)
      (Invisible.restrict h (algebraMap ℚ Dyadic.Field2))⟩

theorem unconditional :
    ∃ (v : Ultrafilter ℕ) (hv : (v : Filter ℕ) ≤ Filter.atTop),
    letI := scalars Γ v hv
    Hat.Single (sensor Γ v hv) ∧ weight (sensor Γ v hv) = 1/2 ∧
    Findings v hv (shearFunctions Γ v hv) ∧ Findings v hv (rationalFunctions Γ v hv) := by
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le (Filter.atTop : Filter ℕ)
  exact ⟨v,hv,(seven_probe v hv).2.2⟩

#print axioms Code.exact_test
#print axioms findings
#print axioms seven_probe
#print axioms unconditional

end Graviterra.Probe
