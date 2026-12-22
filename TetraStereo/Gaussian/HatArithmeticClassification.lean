import TetraStereo.Gaussian.HatArithmeticProfile

/-!
# Graviterra — classification by the scalar rank profile

Consider a single named predicate of fixed finite arity preserved by
every center-linear endomorphism on the function space. The ranks of
its parts killed by each central scalar form a complete invariant under
invertible natural coordinate changes. The possible profiles are exactly
the sums of clipped values of lists in the unit interval, one value per
coordinate. An unordered list classifies one such predicate. Simultaneous
classification of a family of predicates is outside this statement.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Function Set Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  {I : Type} [Fintype I] {P Q : Set (I → Space S)}

local instance (priority := high) scalarAction : Module (Center S) (Space S) := action S

def Admissible (P : Set (I → Space S)) := Named P ∧ Invariant (Center S) P

def Equivalent (P Q : Set (I → Space S)) : Prop :=
  ∃ E : Coordinates S I, Natural E ∧ ∀ x, x ∈ P ↔ E x ∈ Q

def HasValues (P : Set (I → Space S)) (r : I → ℝ) : Prop :=
  (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧
    ∀ a : Center S, rank (slice a P) = Profile.curve r (1 - imageRank a.val)

include d hn

theorem values (h : Admissible P) :
    ∃ b : I → Center S, HasValues P ((valuation d hn).v ∘ b) ∧
      ∃ E : Coordinates S I, Natural E ∧ ∀ x, x ∈ P ↔ E x ∈ block b := by
  obtain ⟨E,b,hE,hb⟩ := diagonal_form d hn h.1 h.2
  have he : ∀ x, x ∈ P ↔ E x ∈ block b := hb
  exact ⟨b,⟨fun i => (valuation d hn).bounds (b i),fun a =>
    (same_slices d hn hE h.1 he a).trans (block_profile d hn b a)⟩,E,hE,he⟩

theorem realized (r : I → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    ∃ P : Set (I → Space S), Admissible P ∧ HasValues P r := by
  choose b hb using fun i => full_interval d hn (r i) (hr i).1 (hr i).2
  refine ⟨block b,⟨block_named d hn b,?_⟩,hr,fun a => ?_⟩
  · intro T x hx i
    exact kernel_invariant (b i) T (x i) (hx i)
  have e : (fun i => (valuation d hn).v (b i)) = r := funext hb
  have h := block_profile d hn b a
  rw [e] at h
  exact h

theorem permutation {r s : I → ℝ} (hr : HasValues P r) (hs : HasValues Q s)
    (h : ∀ a : Center S, rank (slice a P) = rank (slice a Q)) :
    ∃ e : I ≃ I, ∀ i, s (e i) = r i := by
  apply Profile.recover hr.1 hs.1
  intro t ht ht'
  obtain ⟨a,ha⟩ := full_interval d hn t ht ht'
  change 1 - imageRank a.val = t at ha
  rw [← ha,← hr.2 a,← hs.2 a,h a]

theorem classification (hp : Admissible P) (hq : Admissible Q) :
    Equivalent P Q ↔ ∀ a : Center S, rank (slice a P) = rank (slice a Q) := by
  constructor
  · rintro ⟨E,hE,he⟩
    exact same_slices d hn hE hp.1 he
  intro h
  obtain ⟨b,hb,E,hE,he⟩ := values d hn hp
  obtain ⟨c,hc,F,hF,hf⟩ := values d hn hq
  obtain ⟨e,hs⟩ := permutation d hn hb hc h
  refine ⟨E.trans ((permute (Center S) (Space S) e.symm).trans F.symm),
    hE.trans ((Natural.permute _ _ _).trans hF.symm),fun x => ?_⟩
  rw [he,hf]
  change E x ∈ block b ↔ F (F.symm (E x ∘ e.symm)) ∈ block c
  rw [F.apply_symm_apply]
  constructor
  · intro hx j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Function.comp_apply,e.symm_apply_apply]
    exact kernel_le d hn (hs i).ge (hx i)
  intro hx i
  have hy := hx (e i)
  rw [Function.comp_apply,e.symm_apply_apply] at hy
  exact kernel_le d hn (hs i).le hy

omit d hn in
theorem gaussian_classification (J : Type) [Fintype J] [Nonempty J]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian J u hu
    letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
    (∀ P Q : Set (I → Space G), Admissible P → Admissible Q →
      (Equivalent P Q ↔ ∀ a : Center G, rank (slice a P) = rank (slice a Q))) ∧
    (∀ P : Set (I → Space G), Admissible P → ∃ r, HasValues P r) ∧
    ∀ r : I → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      ∃ P : Set (I → Space G), Admissible P ∧ HasValues P r := by
  let G := Shear.gaussian J u hu
  letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
  have d := gaussian_dyadic J u hu
  have h := depth_diverges J u hu
  refine ⟨fun _ _ => classification d h,?_,realized d h⟩
  intro P hp
  obtain ⟨b,hb,_⟩ := values d h hp
  exact ⟨_,hb⟩

#print axioms values
#print axioms realized
#print axioms permutation
#print axioms classification
#print axioms gaussian_classification

end Graviterra.Hat.Arithmetic.Vectors
