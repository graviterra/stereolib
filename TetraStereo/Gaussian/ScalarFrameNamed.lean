import TetraStereo.Gaussian.ScalarFrameMarked

/-!
# Graviterra — recovering the old graphs under the same ring embedding

Both halves of the commutant correspondence are respected. The old
total graphs of the first geometry map onto those of the enlarged
geometry that commute with all broadcasts. The central part is already
onto without imposing the broadcast condition separately.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold.Marked

open Function Set Hat Shear ScalarTerms ScalarTable Reconstruction
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  {D E : Old (V I u hu)} {s : Selection D} {b : Selection E}
  {Φ : Module.End ℚ (V I u hu) →+* Module.End ℚ (V I u hu)} (p : Marked s b Φ)

local notation "R" => Module.End ℚ (V I u hu)
include p

theorem onto_preserver {f : R} (hf : EndPreserves E f) :
    ∃ h : R, EndPreserves D h ∧ Φ h = f := by
  change f ∈ endRing b.experiment_sub.old at hf
  rw [← p.image,Subring.mem_map] at hf
  exact hf

theorem graph (f : R) :
    E.has (ScalarTerms.graph (Φ f)) ↔ D.has (ScalarTerms.graph f) := by
  rw [← commutant b.experiment_sub.old b.closed b.linear,
    ← commutant s.experiment_sub.old s.closed s.linear]
  constructor
  · intro k g hg
    have e : Φ g * Φ f = Φ f * Φ g :=
      LinearMap.ext (k (Φ g) ((p.preserves g).mpr hg))
    rw [← map_mul,← map_mul] at e
    exact DFunLike.congr_fun (p.injective e)
  intro k g hg
  obtain ⟨z,hz,rfl⟩ := p.onto_preserver hg
  have e : z * f = f * z := LinearMap.ext (k z hz)
  have a := congrArg Φ e
  rw [map_mul,map_mul] at a
  exact DFunLike.congr_fun a

theorem named (f : R) :
    (∃ z : R, D.has (ScalarTerms.graph z) ∧ Φ z = f) ↔
      E.has (ScalarTerms.graph f) ∧ Uniform f := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(p.graph z).mpr hz,(p.range _).mp ⟨z,rfl⟩⟩
  rintro ⟨h,k⟩
  obtain ⟨z,rfl⟩ := (p.range f).mpr k
  exact ⟨z,(p.graph z).mp h,rfl⟩

theorem central (f : R) :
    (∃ z : R, D.has (ScalarTerms.graph z) ∧ EndPreserves D z ∧ Φ z = f) ↔
      E.has (ScalarTerms.graph f) ∧ EndPreserves E f := by
  constructor
  · rintro ⟨z,h,k,rfl⟩
    exact ⟨(p.graph z).mpr h,(p.preserves z).mpr k⟩
  rintro ⟨h,k⟩
  obtain ⟨z,hz,rfl⟩ := p.onto_preserver k
  exact ⟨z,(p.graph z).mp h,hz,rfl⟩

#print axioms onto_preserver
#print axioms graph
#print axioms named
#print axioms central

end Graviterra.Gaussian.Fold.Marked
end
