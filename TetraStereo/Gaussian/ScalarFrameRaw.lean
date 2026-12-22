import TetraStereo.Gaussian.ScalarFrameGenerate
import TetraStereo.Gaussian.ScalarFrameMarked

/-!
# Graviterra — one ring embedding for raw cuts and for their completion

The change of basis is corrected by an automorphism fixing the old
predicates. In particular it still sends each original covariant cut
to its common-coordinate counterpart, before any rank limits are taken.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold.Family

open Function Set Hat Hat.FiniteCopies Shear ScalarTerms ScalarTable Reconstruction Align
open ArithmeticClosure (move Match)
variable {I A : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)] {F : Family A}
  {z : A → I → A} {L : Frames I} {g : V I u hu ≃+ V I u hu}

local notation "R" => Module.End ℚ (V I u hu)
local notation "W" => V I u hu
local notation "C" => F.coordinated u hu z
local notation "B" => F.together I u hu

namespace Aligned

variable (h : F.Aligned z L)
  (m : Match (F.coordinated u hu z).completed (change u hu L).symm (shear I u hu) g)

include h m in
theorem generator (a : A) (v : Unit → W) :
    v ∈ F.label u hu (z a) ↔ g ∘ v ∈ F.label u hu (constant I a) := by
  have p : (C).completed.has (F.label u hu (z a)) := (C).seen _ ⟨a,rfl⟩
  have e := m.predicates (ArithmeticClosure.contains (C).inside p) v
  change _ ↔ g ∘ v ∈ Retag.pull (change u hu L) (F.label u hu (z a)) at e
  have id : Retag.pull (change u hu L) (F.label u hu (z a)) = F.label u hu (constant I a) :=
    h.raw u hu a
  rwa [id] at e

include h m in
theorem keeps_iff (f : R) : (B).keeps (move g f) ↔ (C).keeps f := by
  have id (v : Unit → W) : move g f ∘ (g ∘ v) = g ∘ (f ∘ v) := by
    funext j
    simp only [comp_apply,ArithmeticClosure.move_apply,AddEquiv.symm_apply_apply]
  constructor
  · rintro k _ ⟨a,rfl⟩ v hv
    apply (h.generator m a _).mpr
    rw [← id]
    exact k _ ⟨a,rfl⟩ _ ((h.generator m a v).mp hv)
  rintro k _ ⟨a,rfl⟩ v
  obtain ⟨w,rfl⟩ : ∃ w : Unit → W, g ∘ w = v :=
    ⟨g.symm ∘ v,funext fun _ => g.apply_symm_apply _⟩
  intro hv
  rw [id]
  exact (h.generator m a _).mp (k _ ⟨a,rfl⟩ w ((h.generator m a w).mpr hv))

variable (u hu)
include h
theorem both :
    ∃ Φ, Marked (F.selected_coords u hu z) (F.selected_many I u hu) Φ ∧
      ∀ f : R, EndPreserves (F.prior I u hu) (Φ f) ↔ (C).keeps f := by
  obtain ⟨j,c,a,p⟩ := marked (F.selected_coords u hu z) (F.selected_together I u hu)
    (T := (change u hu L).symm) (h.down u hu) (h.up u hu)
    (graph_back u hu L) (graph_change u hu L) (F.below_shared I u hu) (F.contains I u hu)
  exact ⟨_,p,fun f => (F.prior_diagonal I u hu c (move j f)).trans (h.keeps_iff a f)⟩

#print axioms generator
#print axioms keeps_iff
#print axioms both

end Aligned
end Graviterra.Gaussian.Fold.Family
end
