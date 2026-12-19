import TetraStereo.Combinatorics.UniversalRingFlexClosure

/-!
# Which constrained state families resolve every subgroup?

For an abelian ambient group M one only needs to test point stabilizers.
No individual state needs trivial stabilizer. Different states may expose
different meet-irreducibles. The point criterion also holds for an individual
normal meet-irreducible target in a noncommutative finite group.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex

section General
variable {M X : Type*} [Group M] [MulAction M X] {H : Subgroup M}

theorem point_bound (x : X) :
    envelope X H ≤ H ⊔ MulAction.stabilizer M x := by
  intro g h
  obtain ⟨k,hk,e⟩ := h x
  have hs : k⁻¹ * g ∈ MulAction.stabilizer M x := by
    rw [MulAction.mem_stabilizer_iff,mul_smul,← e,inv_smul_smul]
  simpa only [mul_inv_cancel_left] using Subgroup.mul_mem_sup hk hs

theorem point_suffices (x : X) (h : MulAction.stabilizer M x ≤ H) :
    envelope X H = H := by
  exact le_antisymm ((point_bound x).trans (sup_le le_rfl h)) (le_envelope X H)

/-- A pointwise product criterion. The converse uses normality. -/
theorem normal_meet [H.Normal] (g : M) :
    g ∈ envelope X H ↔ ∀ x : X, g ∈ H ⊔ MulAction.stabilizer M x := by
  refine ⟨fun h x => point_bound x h,?_⟩
  intro h x
  obtain ⟨k,hk,s,hs,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (h x)
  exact ⟨k,hk,by rw [mul_smul,MulAction.mem_stabilizer_iff.mp hs]⟩

theorem normal_single_iff [Finite M] [H.Normal] (irr : InfIrred H) :
    envelope X H = H ↔ ∃ x : X, MulAction.stabilizer M x ≤ H := by
  refine ⟨fun eq => ?_,fun ⟨x,h⟩ => point_suffices x h⟩
  have meet : ∀ g, g ∈ H ↔ ∀ x : X, g ∈ H ⊔ MulAction.stabilizer M x := by
    intro g
    rw [← normal_meet,eq]
  obtain ⟨x,e⟩ := single_witness irr _ meet
  exact ⟨x,le_sup_right.trans e.le⟩

assert_kernel_only point_bound
assert_kernel_only point_suffices
assert_kernel_only normal_meet
assert_kernel_only normal_single_iff

end General

variable {M X : Type*} [CommGroup M] [MulAction M X] [Finite M]

theorem abelian_iff :
    Identifies M X ↔
      ∀ H : Subgroup M, InfIrred H → ∃ x : X, MulAction.stabilizer M x ≤ H := by
  rw [identifies_iff]
  exact ⟨fun h L hl => (normal_single_iff hl).mp (h L hl),
    fun h L hl => (normal_single_iff hl).mpr (h L hl)⟩

assert_kernel_only abelian_iff

end TetraStereo.Combinatorics.RingBoundary.Flex
