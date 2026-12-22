import TetraStereo.Gaussian.HatArithmeticGenerators
import TetraStereo.Gaussian.HatArithmeticFiniteSpan
import TetraStereo.Gaussian.HatArithmeticAttainment
import TetraStereo.Gaussian.HatArithmeticSeparation

/-!
# Graviterra — when the input contains a finite generating family

A set of finite tuples contains a finite subset generating its scalar
hull if and only if its additive automorphism-orbit span is already
entropy closed. Equivalently that algebraic span contains some single
generator of the hull. In arity one every positive strict cut shows
why the closure step is essential.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Set Extension
attribute [local instance] Entropy.metric

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  {I : Type} [Fintype I] (P : Set (I → Space S))

local instance (priority := high) scalarInside : Module (Center S) (Space S) := action S

def Inside (P : Set (I → Space S)) := ∃ F : Finset (I → Space S),
  (F : Set (I → Space S)) ⊆ P ∧ Hull (Center S) (F : Set (I → Space S)) = Hull (Center S) P

def InSpan (P : Set (I → Space S)) :=
  ∃ x ∈ orbitSpan (Center S) P, Hull (Center S) P = Hull (Center S) {x}

include d hn

theorem span_single (x : I → Space S) :
    (orbitSpan (Center S) {x} : Set (I → Space S)) = Hull (Center S) {x} := by
  let A := orbitSpan (Center S) {x}
  have hx : x ∈ A := subset_span {x} (Center S) rfl
  have h := (reflective_iff A).mp (span_reflected {x})
  refine Set.Subset.antisymm (subset_closure.trans (generation d hn {x}).1.subset) ?_
  intro y hy
  obtain ⟨T,rfl⟩ := (singleton_orbit (tests d hn) x y).mp hy
  exact h T x hx

theorem finite_span_named (F : Finset (I → Space S)) :
    Named (orbitSpan (Center S) (F : Set (I → Space S)) : Set (I → Space S)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty,orbit_empty]
    exact ⟨_,hat_bot _ _⟩
  | @insert x F _ ih =>
    have hs : Named (orbitSpan (Center S) {x} : Set (I → Space S)) := by
      rw [span_single d hn]
      exact equations_named (generation d hn {x}).2
    obtain ⟨A,hA⟩ := hs
    obtain ⟨B,hB⟩ := ih
    rw [Finset.coe_insert,← Set.singleton_union,orbit_union]
    refine ⟨A ⊔ B,?_⟩
    rw [hat_sup,hA,hB]
    exact Set.ext fun _ => AddSubgroup.mem_sup.symm

theorem inside_closed (h : Inside P) :
    IsClosed (orbitSpan (Center S) P : Set (I → Space S)) := by
  obtain ⟨F,hF,e⟩ := h
  have hc := arithmetic_closed (finite_span_named d hn F)
  apply isClosed_of_closure_subset
  rw [(generation d hn P).1,← e,← (generation d hn _).1,hc.closure_eq]
  exact orbit_mono (Center S) hF

theorem closed_in_span (h : IsClosed (orbitSpan (Center S) P : Set (I → Space S))) : InSpan P := by
  obtain ⟨x,hx,e,_⟩ := single_generator d hn P
  rw [← (generation d hn P).1,h.closure_eq] at hx
  exact ⟨x,hx,e⟩

theorem in_span_inside (h : InSpan P) : Inside P := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨F,hF,hm⟩ := orbit_finite (Center S) hx
  have hx' : x ∈ Hull (Center S) (F : Set (I → Space S)) :=
    (generation d hn (F : Set (I → Space S))).1.subset (subset_closure hm)
  refine ⟨F,hF,Set.Subset.antisymm (hull_le _ (generation d hn P).2
    (hF.trans (hull_contains P (Center S)))) ?_⟩
  rw [e]
  exact hull_le _ (generation d hn _).2 (Set.singleton_subset_iff.mpr hx')

theorem finite_criterion :
    (Inside P ↔ IsClosed (orbitSpan (Center S) P : Set (I → Space S))) ∧
      (Inside P ↔ InSpan P) := by
  have a := inside_closed d hn P
  have b := closed_in_span d hn P
  have c := in_span_inside d hn P
  exact ⟨⟨a,c ∘ b⟩,⟨b ∘ a,c⟩⟩

omit d hn in
theorem gaussian_finite (J : Type) [Fintype J] [Nonempty J]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian J u hu
    letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
    (∀ P : Set (I → Space G),
      (Inside P ↔ IsClosed (orbitSpan (Center G) P : Set (I → Space G))) ∧
        (Inside P ↔ InSpan P)) ∧
    (∀ P : Set (Unit → Space G), P.Nonempty → (Inside P ↔ ∃ x ∈ P, height (x ()) = peak P)) ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ y ∈ Hull (Center G) (strict G r), ∀ F : Finset (Unit → Space G),
        (F : Set (Unit → Space G)) ⊆ strict G r →
          y ∉ Hull (Center G) (F : Set (Unit → Space G)) := by
  let G := Shear.gaussian J u hu
  letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
  have d := gaussian_dyadic J u hu
  have h := depth_diverges J u hu
  exact ⟨finite_criterion d h,finite_generators d h,fun _ => not_finitary d h⟩

#print axioms span_single
#print axioms finite_span_named
#print axioms finite_criterion
#print axioms gaussian_finite

end Graviterra.Hat.Arithmetic.Vectors
