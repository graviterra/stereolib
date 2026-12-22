import TetraStereo.Gaussian.HatArithmeticClosure
import TetraStereo.Gaussian.HatArithmeticReflections
import TetraStereo.Gaussian.HatBicommutant
import TetraStereo.Gaussian.ScalarInvolutive

/-!
# Graviterra — entropy closure and the preserving involutions

For a rational arithmetic space, an additive subgroup of a finite tuple
space is a named predicate precisely when it is entropy closed and
invariant under the componentwise action of every preserving involution.
This imposes no continuity assumption on the involutions themselves.
-/

noncomputable section
namespace Graviterra.Hat.Entropy

open Set Reconstruction ScalarTerms Arithmetic.Reflections
attribute [local instance] metric

variable {S : System} [Module ℚ (Space S)] {I : Type} [Fintype I]
  (X : AddSubgroup (I → Space S))

def Stable (X : AddSubgroup (I → Space S)) :=
  ∀ T : Module.End ℚ (Space S), EndPreserves (table S) T → T*T = 1 →
    ∀ x ∈ X, T ∘ x ∈ X

omit [Fintype I] in
theorem stable_iff :
    Stable X ↔ ∀ T : Module.End ℚ (Space S), EndPreserves (table S) T →
      ∀ x ∈ X, T ∘ x ∈ X := by
  have h : InAmbient (ambient S) (table S) := by intro J _ P hp; exact hp
  obtain ⟨_,_,p⟩ := doubling h
  exact (criterion X p).symm

theorem fills (h : Stable X) : unionInside X = (X : Set (I → Space S)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,hp,hx⟩
    exact hp hx
  intro x hx
  refine ⟨support x,?_,support_mem x⟩
  intro y hy
  obtain ⟨T,hT,rfl⟩ := (support_orbit x y).mp hy
  exact (stable_iff X).mp h T hT x hx

theorem closure_named (h : Stable X) :
    Named (closure (X : Set (I → Space S))) := by
  rw [← fills X h]
  exact union_closed X

theorem reconstruct :
    Named (X : Set (I → Space S)) ↔ IsClosed (X : Set (I → Space S)) ∧ Stable X := by
  constructor
  · intro hn
    exact ⟨((closed_iff X).mp hn).1,fun _ hT _ => hT hn⟩
  rintro ⟨hc,h⟩
  exact hc.closure_eq ▸ closure_named X h

#print axioms stable_iff
#print axioms fills
#print axioms closure_named
#print axioms reconstruct

end Graviterra.Hat.Entropy
