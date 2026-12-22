import TetraStereo.Gaussian.ProbeConcrete
import TetraStereo.Gaussian.ProbeRadius
import TetraStereo.Gaussian.ScalarMaximal

/-!
# Graviterra — the probe is outside the completed observation diagram

The original diagram is allowed finite-arity operations and rank
limits. All of its labels are fixed as sets by every nonzero hidden
rational function. Every image of the new probe is a distance at
least 1/2 from every original unary label. Zero attains the bound.
-/

noncomputable section
namespace Graviterra.Probe

open Hat Gaussian Set ScalarTerms

variable {S : System} {K : Type} [Field K]
  {ρ : RatFunc K →+* AddMonoid.End (Space S)} {X Y : Set (Space S)}
  {D : Old (Space S)}

def Invisible (D : Old (Space S)) (ρ : RatFunc K →+* AddMonoid.End (Space S)) :=
  ∀ {J : Type} [Fintype J] {P : Set (J → Space S)}, D.has P →
    ∀ a, a ≠ 0 → (fun v => ρ a ∘ v) '' P = P

lemma Invisible.one (s : Invisible D ρ) (h : D.has (unary Y)) {a} (ha : a ≠ 0) :
    ρ a '' Y = Y := by
  have e := s h a ha
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact e.subset (show (fun _ : Unit => ρ a x) ∈ (fun v => ρ a ∘ v) '' unary Y from
      ⟨fun _ => x,hx,rfl⟩)
  intro hy
  obtain ⟨x,hx,hxy⟩ := e.symm.subset (show (fun _ : Unit => y) ∈ unary Y from hy)
  exact ⟨x (),hx,congrFun hxy ()⟩

def Beyond (D : Old (Space S)) (ρ : RatFunc K →+* AddMonoid.End (Space S))
    (X : Set (Space S)) :=
  (¬ D.has (unary X)) ∧
    ∀ a, a ≠ 0 → (¬ D.has (unary (ρ a '' X))) ∧
      (∀ Y, D.has (unary Y) → 1/2 ≤ dist (ρ a '' X) Y) ∧
      ∃ Y, D.has (unary Y) ∧ dist (ρ a '' X) Y = 1/2

theorem Code.beyond (c : Code ρ X) (h : Invisible D ρ) (i : InAmbient (ambient S) D) :
    Beyond D ρ X := by
  refine ⟨fun he => c.not_fixed (h.one he RatFunc.X_ne_zero),fun a ha => ?_⟩
  have b (Y : Set (Space S)) (hy : D.has (unary Y)) : 1/2 ≤ dist (ρ a '' X) Y :=
    c.old_bound ha (single.mpr (i hy)) (h.one hy RatFunc.X_ne_zero)
  refine ⟨?_,b,{0},?_,c.tie ha⟩
  · intro he
    have e := b _ he
    rw [dist_eq_zero] at e
    norm_num at e
  have ht : unary ({0} : Set (Space S)) = {0} := by
    ext x
    change x () = 0 ↔ x = 0
    exact ⟨fun e => funext fun j => by cases j; exact e,by rintro rfl; rfl⟩
  rw [ht]
  exact ScalarTable.bot_has D

theorem Invisible.restrict {L : Type} [Field L] (s : Invisible D ρ) (f : L →+* K) :
    Invisible D (ρ.comp (base f)) :=
  fun {_} [_] {_} h _ ha => s h _ (IsUnit.map (base f) ha.isUnit).ne_zero

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

theorem old_fixed : Invisible (observed I u hu) (shearFunctions I u hu) := by
  intro J _ P hp
  exact shearFunctions_fixed I u hu P ((experiment I u hu).old hp)
    (keep_shear u hu (codes I) hp)

theorem dyadic_beyond : Beyond (observed I u hu) (shearFunctions I u hu) (sensor I u hu) :=
  (dyadic_code I u hu).beyond (old_fixed I u hu) (experiment I u hu).old

theorem rational_beyond :
    Beyond (observed I u hu) (rationalFunctions I u hu) (sensor I u hu) :=
  (rational_code I u hu).beyond (Invisible.restrict (old_fixed I u hu) (algebraMap ℚ Dyadic.Field2))
    (experiment I u hu).old

#print axioms Invisible.one
#print axioms Code.beyond
#print axioms Invisible.restrict
#print axioms old_fixed
#print axioms dyadic_beyond
#print axioms rational_beyond

end Graviterra.Probe
