import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanDuo

/-! # Uniform continuity transfers an odd map without zeros to a coloring
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

open Metric
variable {J K I : Type*} [Fintype J] [Fintype K] [Fintype I]
  {F : Space J × Space K → Space I}

theorem duo_compact (J K : Type*) [Fintype J] [Fintype K] : IsCompact (duo J K) :=
  (isCompact_sphere _ _).prod (isCompact_sphere _ _)

theorem sphere_live (L : Type*) [Fintype L] [Nonempty L] : above L ∈ sphere (0 : Space L) 1 := by
  rw [mem_sphere_zero_iff_norm]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; simp [above]
  simpa [above] using norm_le_pi_norm (above L) (Classical.arbitrary L)

theorem duo_live (J K : Type*) [Fintype J] [Fintype K] [Nonempty J] [Nonempty K] :
    (duo J K).Nonempty := by
  exact ⟨(above J,above K),sphere_live J,sphere_live K⟩

theorem fine_odd [Nonempty J] [Nonempty K] (c : ContinuousOn F (duo J K))
    (n : ∀ z ∈ duo J K, F z ≠ 0) :
    ∃ δ > 0, ∀ x ∈ duo J K, ∀ y ∈ duo J K, dist x y < δ → dist (F x) (F y) < ‖F x‖ := by
  obtain ⟨z,e,m⟩ := (duo_compact J K).exists_isMinOn (duo_live J K) c.norm
  have u := (duo_compact J K).uniformContinuousOn_of_continuous c
  obtain ⟨δ,d,b⟩ := uniformContinuousOn_iff.mp u _ (norm_pos_iff.mpr (n z e))
  exact ⟨δ,d,fun x h y k t => (b x h y k t).trans_le (m h)⟩

theorem to_guard [Nonempty J] [Nonempty K] [Nonempty I] (c : ContinuousOn F (duo J K))
    (n : ∀ z ∈ duo J K, F z ≠ 0)
    (l : ∀ z ∈ duo J K, F (-z.1,z.2) = -F z)
    (r : ∀ z ∈ duo J K, F (z.1,-z.2) = -F z) :
    ∃ N : ℕ, 0 < N ∧ Guard (fun x => ink (F (readPair N x))) N := by
  obtain ⟨δ,d,w⟩ := fine_odd c n
  obtain ⟨N,m,t⟩ := mesh_exists d
  refine ⟨N,m,?_⟩
  intro S p T q a b
  refine ⟨?_,?_,?_⟩
  · intro x h y u
    exact ink_near (w _ (pair_mem m a b h) _ (pair_mem m a b u) (pair_close d t h u))
  · intro x h
    have v := pair_mem m a b h
    dsimp only
    rw [neg_left m a h,l _ v,ink_neg (n _ v)]
  intro x h
  have v := pair_mem m a b h
  dsimp only
  rw [neg_right m b h,r _ v,ink_neg (n _ v)]

assert_kernel_only to_guard
end
end TetraStereo.Clar.Six.Fan
