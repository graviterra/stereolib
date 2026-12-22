import TetraStereo.Gaussian.HatArithmeticReconstruction
import TetraStereo.Gaussian.HatArithmeticNatural
import TetraStereo.Gaussian.HatArithmeticCurve

/-!
# Graviterra — the central rank profile

Intersect a label with the tuples killed by a central scalar. The resulting
rank is invariant under every natural coordinate change. In diagonal form
it is the sum of the diagonal values clipped at the value of the test.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Function Set Extension ScalarWitness

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  {I : Type} [Fintype I] {P Q : Set (I → Space S)}

local instance (priority := high) act : Module (Center S) (Space S) := action S

abbrev Coordinates (S : System) [Module ℚ (Space S)] (I : Type) :=
  (I → Space S) ≃ₗ[Center S] (I → Space S)

def slice (a : Center S) (P : Set (I → Space S)) := P ∩ {x | ∀ i, a.val (x i) = 0}

def block (b : I → Center S) : Set (I → Space S) :=
  box (fun i => {x | (b i).val x = 0})

include d hn

omit [Fintype I] in
theorem block_named (b : I → Center S) : Named (block b) := by
  choose P hP using fun i => (scalar_data d hn (b i)).2.1
  exact ⟨productLabel P,by rw [hat_product P]; simp only [hP,block,box]⟩

theorem slice_named (a : Center S) (hp : Named P) : Named (slice a P) :=
  named_cap hp (block_named d hn (fun _ : I => a))

theorem natural_rank {E : Coordinates S I} (he : Natural E) (hp : Named P) :
    rank P = rank (E '' P) := by
  obtain ⟨u,l,hu⟩ := free_vector d hn
  have hg : (ambient S).alg.has (ScalarTable.plot E) :=
    equations_named (he.graph u l hu)
  have hk : ScalarTable.part E P = {0} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨(ambient S).zero hp,E.map_zero⟩)
    exact fun _ hx => Set.mem_singleton_iff.mpr (E.injective (hx.2.trans E.map_zero.symm))
  have eq := ScalarTable.nullity (ranks S) hg hp
  rw [hk,(ranks S).empty,add_zero] at eq
  exact eq

theorem same_slices {E : Coordinates S I} (he : Natural E) (hp : Named P)
    (h : ∀ x, x ∈ P ↔ E x ∈ Q) (a : Center S) :
    rank (slice a P) = rank (slice a Q) := by
  have hk (x : I → Space S) : (∀ i, a.val (x i) = 0) ↔ ∀ i, a.val (E x i) = 0 := by
    change (∀ i, (a • x) i = 0) ↔ ∀ i, (a • E x) i = 0
    rw [← map_smul]
    exact ⟨fun e => by rw [show a • x = 0 from funext e,E.map_zero]; exact fun _ => rfl,
      fun e => congrFun (E.injective ((show E (a • x) = 0 from funext e).trans E.map_zero.symm))⟩
  have him : E '' slice a P = slice a Q := by
    ext y
    obtain ⟨x,rfl⟩ := E.surjective y
    rw [E.injective.mem_set_image]
    exact and_congr (h x) (hk x)
  rw [natural_rank d hn he (slice_named d hn a hp),him]

theorem intersection (a b : Center S) :
    let K := {x | a.val x = 0} ∩ {x | b.val x = 0}
    Hat.Single K ∧ weight K = min ((valuation d hn).v a) ((valuation d hn).v b) := by
  rcases le_total ((valuation d hn).v a) ((valuation d hn).v b) with h|h
  · rw [inter_eq_self_of_subset_left (kernel_le d hn h),min_eq_left h]
    exact (scalar_data d hn a).2
  rw [inter_eq_self_of_subset_right (kernel_le d hn h),min_eq_right h]
  exact (scalar_data d hn b).2

theorem block_profile (b : I → Center S) (a : Center S) :
    rank (slice a (block b)) =
      Profile.curve (fun i => (valuation d hn).v (b i)) ((valuation d hn).v a) := by
  let K := fun i => {x | a.val x = 0} ∩ {x | (b i).val x = 0}
  have he : slice a (block b) = box K := by
    ext x
    exact ⟨fun h i => ⟨h.2 i,h.1 i⟩,fun h => ⟨fun i => (h i).2,fun i => (h i).1⟩⟩
  rw [he,product_rank K (fun i => (intersection d hn a (b i)).1)]
  exact Finset.sum_congr rfl fun i _ => (intersection d hn a (b i)).2

#print axioms block_named
#print axioms natural_rank
#print axioms same_slices
#print axioms intersection
#print axioms block_profile

end Graviterra.Hat.Arithmetic.Vectors
