import TetraStereo.Gaussian.ScalarFrameRing

/-!
# Graviterra — the least diagram from component tests and selectors

Only broadcasts need to be adjoined to the common tests. All partial
selectors and all independent choices of tests are then available.
The statement applies separately to finite syntax and to rank closure.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Hat.FiniteCopies Shear ScalarTerms ScalarTable Reconstruction
open Cycle (broadcast)
variable {I J A : Type} [Fintype I] [Nonempty I] [Fintype J] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} {D E : Old (V I u hu)}

def Broadcasts (D : Old (V I u hu)) : Prop :=
  ∀ i, D.has (ScalarTerms.graph (broadcast u hu i))

theorem broadcasts (D : Old (V I u hu)) : Broadcasts (pulled D) :=
  fun i => selector u hu D (fun _ => some i)

theorem encode_label (h : Broadcasts E) : E.has (plot (encode (J := J))) := by
  let f (p : J × I) (b : Bool) : J ⊕ (J × I) := if b then .inr p else .inl p.1
  have a := E.all (fun p : J × I => {v : J ⊕ (J × I) → V I u hu |
      broadcast u hu p.2 (v (.inl p.1)) = v (.inr p)})
    (fun p => E.pull (f p) (h p.2))
  convert a using 1
  ext v
  change v ∘ Sum.inr = encode (v ∘ Sum.inl) ↔ _
  rw [eq_comm,funext_iff]
  simp only [encode_apply]
  rfl

theorem minimal (sub : ScalarJoint.Contains D E) (h : Broadcasts E) :
    ScalarJoint.Contains (pulled D) E := by
  intro K _ P hp
  rw [← decodes P]
  exact ScalarMatrixRules.map_preimage (encode_label h) (sub hp)

namespace Family
variable [Module ℚ (V I u hu)] (F : Family A) (I u hu)

def prior := pulled (F.together I u hu).finite

theorem first (f : I → A) :
    (F.prior I u hu).has (hat (testLabel (F.bases I f) (F.weights I f) Unit u hu)) := by
  change (F.together I u hu).finite.has (amp _)
  rw [F.split_test I u hu f]
  refine (F.together I u hu).finite.all (fun i => {v | slice i v ∈ hat
    (testLabel (F.bases I (constant I (f i))) (F.weights I (constant I (f i))) Unit u hu)}) ?_
  exact fun i => (F.together I u hu).finite.pull (fun j => (j,i))
    ((F.together I u hu).into _ ⟨f i,rfl⟩)

theorem before : ScalarJoint.Contains (F.together I u hu).finite (F.prior I u hu) := by
  intro K _ P hp
  apply hp _ (linear _ (F.together I u hu).lin)
  rintro _ ⟨a,rfl⟩
  exact F.first I u hu (constant I a)

theorem prior_sub : ScalarJoint.Contains (F.prior I u hu) (F.many I u hu) := by
  intro K _ P hp
  exact ScalarClosed.into (ranks _) (F.together I u hu).inc hp

theorem prior_shared : ScalarJoint.Contains (F.together I u hu).finite (shared u hu I) :=
  fun {_} [_] {_} hp => F.below_shared I u hu (ScalarClosed.into _ _ hp)

theorem least {E : Old (V I u hu)} (l : WithLinear E ℚ)
    (h : (F.together I u hu).carries E) (b : Broadcasts E) :
    ScalarJoint.Contains (F.prior I u hu) E :=
  minimal (D := (F.together I u hu).finite) (fun {_} [_] {_} hp => hp E l h) b

theorem least_closed {E : Old (V I u hu)} (l : WithLinear E ℚ)
    (cl : ScalarGenerated.Closed (ambient (model I u hu)) E)
    (h : (F.together I u hu).carries E) (b : Broadcasts E) :
    ScalarJoint.Contains (F.many I u hu) E :=
  minimal (D := (F.together I u hu).completed)
    (fun {_} [_] {_} hp => (F.together I u hu).minimal l cl h hp) b

theorem prior_diagonal (c : Chart (model I u hu) I) (f : Module.End ℚ (V I u hu)) :
    EndPreserves (F.prior I u hu) (diagonal c f) ↔ (F.together I u hu).keeps f := by
  rw [(F.together I u hu).preserves]
  refine ⟨pass_down c (F.prior_shared I u hu) (F.before I u hu),?_⟩
  intro h K _ P hp v hv
  have a := (F.selected_many I u hu).experiment_sub.old (F.prior_sub I u hu hp)
  rw [← mem_spread c a,spread_diagonal]
  exact h hp _ ((mem_spread c a _).mpr hv)

#print axioms encode_label
#print axioms minimal
#print axioms first
#print axioms before
#print axioms least
#print axioms least_closed
#print axioms prior_diagonal

end Family
end Graviterra.Gaussian.Fold
end
