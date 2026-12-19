import TetraStereo.Combinatorics.UniversalRingNetworkSensorFailure
import TetraStereo.Combinatorics.UniversalRingNetworkSensorDecode

/-!
# A common symmetry from pooled relative permutations of failed trials

Offsets may differ across samples. The instrument retains the histogram
of displacements between two failures within a sample, summed over samples.
No cross-sample products are taken.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Failure
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open scoped Classical

variable {M J : Type} [Group M] [Fintype M] [Fintype J]

/-- Failure rows in a coordinate system with a sample-specific left offset. -/
def shifted (H : Subgroup M) (a x : M) :=
  ∑ g : M, if a * g ∉ H ∧ a * (g * x) ∉ H then 1 else 0

theorem forget (H : Subgroup M) (a x : M) :
    shifted H a x = histogram H H x := by
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => ?_
  simp [mul_assoc]

def pool (H : J → Subgroup M) (a : J → M) (x : M) :=
  ∑ j, shifted (H j) (a j) x

theorem loss_mass (H : J → Subgroup M) (a : J → M) (x : M) :
    pool H a 1 = pool H a x + ∑ j, if x ∈ H j then 0 else Nat.card (H j) := by
  unfold pool
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [forget,forget,gap,same,inf_idem]

theorem common (H : J → Subgroup M) (a : J → M) (x : M) :
    pool H a x = pool H a 1 ↔ ∀ j, x ∈ H j := by
  rw [loss_mass H a x]
  have z : pool H a x = pool H a x + (∑ j, if x ∈ H j then 0 else Nat.card (H j)) ↔
      (∑ j, if x ∈ H j then 0 else Nat.card (H j)) = 0 := by omega
  rw [z,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr'
  intro j
  by_cases m : x ∈ H j <;> simp [m]

theorem lower (H : J → Subgroup M) (a : J → M) (x : M) :
    pool H a x < pool H a 1 ↔ ∃ j, x ∉ H j := by
  have le : pool H a x ≤ pool H a 1 := by rw [loss_mass H a x]; exact Nat.le_add_right _ _
  rw [lt_iff_le_and_ne, and_iff_right le, Ne,common,not_forall]

/-- The pooled histogram identifies exactly when the earlier anchored
decoder recovers the marked symmetry group for every compatible marking. -/
theorem decoder {I : Type} [Fintype I] (bond : I → I → Prop) (p : I → V)
    (q : J → I → V) (a : J → Perm I) :
    decodes bond p q ↔ ∀ g ∈ needed bond p,
      pool (fun j => candidates bond (q j)) a g < pool (fun j => candidates bond (q j)) a 1 := by
  rw [decode_iff]
  constructor
  · intro h g u
    obtain ⟨j,n⟩ := h g u
    rw [lower]
    exact ⟨j,fun m => n m.2⟩
  intro h g u
  obtain ⟨j,n⟩ := (lower _ a g).mp (h g u)
  exact ⟨j,fun m => n ⟨u.1.1,m⟩⟩

assert_kernel_only forget
assert_kernel_only loss_mass
assert_kernel_only common
assert_kernel_only lower
assert_kernel_only decoder
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Failure
