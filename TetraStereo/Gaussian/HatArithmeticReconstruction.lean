import TetraStereo.Gaussian.HatArithmeticSplit
import TetraStereo.Gaussian.ShearDyadicRows

/-!
# Graviterra — finite reconstruction from the arithmetic center

For any finite index set I, a subset of the I-fold power is both an
arithmetic label and invariant under every endomorphism over the center
if and only if it is the solution set of I homogeneous scalar equations.
One can diagonalize by a coordinate change natural under every such
endomorphism. Neither conclusion assumes that the center is a field.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Function Set Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  {I : Type} [Fintype I] {P : Set (I → Space S)}

theorem equations_named :
    letI := action S
    Equations (Center S) P → Named P := by
  letI := action S
  refine fun h => ?_
  obtain ⟨A,hA⟩ := h
  have h (i : I) : Named {y : I → Space S | row y (A i) = 0} := by
    letI : Nonempty I := ⟨i⟩
    let C : I → AddMonoid.End (Space S) := fun j => (A i j).val.toAddMonoidHom
    have hg (j : I) : HasGraph (C j) := by
      have hc := (core_mem.mp (A i j).property).1
      rw [preservers_commutant] at hc
      exact hc
    exact Shear.OrbitTest.row_kernel (ranks S) (C := C) hg
  choose K hK using h
  obtain ⟨L,hL,_⟩ := all_meets K
  refine ⟨L,hL.trans ?_⟩
  ext y
  change (∀ i, y ∈ hat (K i)) ↔ _
  rw [hA]
  exact forall_congr' fun i => by simp only [hK,Set.mem_setOf_eq]

include d hn

theorem diagonal_form (hp : Named P) :
    letI := action S
    Invariant (Center S) P →
      ∃ (E : (I → Space S) ≃ₗ[Center S] (I → Space S)) (b : I → Center S),
        Natural E ∧ ∀ y, y ∈ P ↔ ∀ i, b i • E y i = 0 := by
  letI := action S
  refine fun hi => ?_
  obtain ⟨L,rfl⟩ := hp
  obtain ⟨x,hx,hg⟩ := generated L
  obtain ⟨E,a,hE,ha⟩ := (splitting d hn).diagonal x
  have complement (i : I) : ∃ b : Center S, range (a i).val = {z | b.val z = 0} := by
    let w := valuation d hn
    obtain ⟨b,hb⟩ := full_interval d hn (1 - w.v (a i)) (sub_nonneg.mpr (w.bounds _).2)
      (sub_le_self _ (w.bounds _).1)
    change w.v b = 1 - w.v (a i) at hb
    have he : w.v (a i) + w.v b = 1 := by rw [add_comm,hb,sub_add_cancel]
    exact ⟨b,image_kernel d hn (a i) b he⟩
  choose b hb using complement
  refine ⟨E,b,hE,fun y => ?_⟩
  have hm : y ∈ hat L ↔ ∃ T : Module.End (Center S) (Space S), T ∘ x = y := by
    constructor
    · intro hy
      obtain ⟨T,hT,he⟩ := (support_orbit x y).mp (hg _ (support_mem x) hy)
      exact ⟨promote T hT,he⟩
    rintro ⟨T,rfl⟩
    exact hi T x hx
  rw [hm,ha]
  exact forall_congr' fun i => Set.ext_iff.mp (hb i) (E y i)

theorem square_system :
    letI := action S
    (Named P ∧ Invariant (Center S) P) ↔ Equations (Center S) P := by
  letI := action S
  constructor
  · rintro ⟨hp,hi⟩
    obtain ⟨E,b,hE,hb⟩ := diagonal_form d hn hp hi
    obtain ⟨u,l,hu⟩ := free_vector d hn
    exact finite_of_diagonal u l hu E hE P b hb
  exact fun h => ⟨equations_named h,h.invariant⟩

omit d hn in
theorem gaussian_scalar_reconstruction (J : Type) [Fintype J] [Nonempty J]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    let G := Shear.gaussian J u hu
    letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
    letI := action G
    Extends (Center G) (Space G) ∧
      (∀ {I : Type} [Fintype I] (P : Set (I → Space G)),
        (Named P ∧ Invariant (Center G) P) ↔ Equations (Center G) P) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        ∃! P : Set (Space G), Hat.Single P ∧ LinearInvariant P ∧ weight P = r := by
  let G := Shear.gaussian J u hu
  letI := rational G (regular_int G (Shear.stageShear J u hu) (Shear.regular J u hu))
  letI := action G
  have d := gaussian_dyadic J u hu
  have h := depth_diverges J u hu
  exact ⟨injective_vectors d h,fun {_} [_] _ => square_system d h,fun _ => interval d h⟩

#print axioms equations_named
#print axioms diagonal_form
#print axioms square_system
#print axioms gaussian_scalar_reconstruction

end Graviterra.Hat.Arithmetic.Vectors
