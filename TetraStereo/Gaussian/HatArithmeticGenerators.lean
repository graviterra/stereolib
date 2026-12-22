import TetraStereo.Gaussian.HatArithmeticOrbitSpan
import TetraStereo.Gaussian.HatArithmeticBoundary

/-!
# Graviterra — the closure and its generators on the arithmetic space

Start with any subset of a finite tuple space. All homogeneous equations
over the arithmetic center define its scalar hull. This set coincides
with the entropy closure of the additive span of all center-linear
automorphic translates. A square system suffices. The hull is generated
by a single tuple, and its single-tuple generators form exactly one
automorphism orbit. The tuple may be outside the original subset.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Set Extension
attribute [local instance] Entropy.metric

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  {I : Type} [Fintype I] (P : Set (I → Space S))

local instance (priority := high) scalarGenerators : Module (Center S) (Space S) := action S

include d hn

theorem closed_span {A : AddSubgroup (I → Space S)} (h : Reflective A) :
    Equations (Center S) (closure (A : Set (I → Space S))) := by
  letI := center_local d hn
  obtain ⟨C,hc,E,he,ha,_⟩ := unrestricted d hn A h
  rw [boundaries d hn h hc he ha]
  exact closed_equations d hn hc he

theorem generation :
    closure (orbitSpan (Center S) P : Set (I → Space S)) = Hull (Center S) P ∧
    Equations (Center S) (Hull (Center S) P) := by
  have e := closed_span d hn (show Reflective (orbitSpan (Center S) P) from span_reflected P)
  have h : closure (orbitSpan (Center S) P : Set (I → Space S)) = Hull (Center S) P := by
    refine Set.Subset.antisymm ?_ (hull_le P e ((subset_span P (Center S)).trans subset_closure))
    intro x hx a ha
    have hn' : Named {z : I → Space S | row z a = 0} := equations_named (row_system _)
    exact closure_minimal (fun _ hz => span_row P a ha _ hz) (arithmetic_closed hn') hx
  exact ⟨h,h ▸ e⟩

theorem hull_fixed : Hull (Center S) P = P ↔ Equations (Center S) P := by
  refine ⟨fun h => h ▸ (generation d hn P).2,fun h => ?_⟩
  exact Set.Subset.antisymm (hull_le P h (Set.Subset.refl _)) (hull_contains P (Center S))

theorem single_generator :
    ∃ x ∈ Hull (Center S) P, Hull (Center S) P = Hull (Center S) {x} ∧
      ∀ y, Hull (Center S) P = Hull (Center S) {y} ↔
        ∃ E : Space S ≃ₗ[Center S] Space S, E ∘ x = y := by
  letI := center_local d hn
  have h := (generation d hn P).2
  obtain ⟨L,hL⟩ := equations_named h
  obtain ⟨x,hx,hg⟩ := generated L
  have hm := hL.subset hx
  have t : Tests (Center S) (Space S) := tests d hn
  have e : Hull (Center S) P = Hull (Center S) {x} := by
    refine Set.Subset.antisymm ?_ (hull_le _ h (Set.singleton_subset_iff.mpr hm))
    intro y hy
    obtain ⟨T,hT,h'⟩ := (support_orbit x y).mp (hg _ (support_mem x) (hL.symm.subset hy))
    exact (singleton_orbit t _ _).mpr ⟨promote T hT,h'⟩
  refine ⟨x,hm,e,fun y => ?_⟩
  rw [e]
  exact same_singleton (splitting d hn) t x y

omit d hn in
theorem gaussian_generators (J : Type) [Fintype J] [Nonempty J]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian J u hu
    letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
    ∀ P : Set (I → Space G),
      (closure (orbitSpan (Center G) P : Set (I → Space G)) = Hull (Center G) P) ∧
      Equations (Center G) (Hull (Center G) P) ∧
      ∃ x ∈ Hull (Center G) P, Hull (Center G) P = Hull (Center G) {x} ∧
        ∀ y, Hull (Center G) P = Hull (Center G) {y} ↔
          ∃ E : Space G ≃ₗ[Center G] Space G, E ∘ x = y := by
  let G := Shear.gaussian J u hu
  letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
  have d := gaussian_dyadic J u hu
  have h := depth_diverges J u hu
  exact fun P => ⟨(generation d h P).1,(generation d h P).2,single_generator d h P⟩

#print axioms closed_span
#print axioms generation
#print axioms hull_fixed
#print axioms single_generator
#print axioms gaussian_generators

end Graviterra.Hat.Arithmetic.Vectors
