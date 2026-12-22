import TetraStereo.Gaussian.TensorDetection

/-!
# Graviterra — tensor records commute with images and unions

All identities hold over arbitrary fields. In particular the image of the
tensor map is the full tensor power of the original image.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Set
universe u v w z
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  (I : Type w) {W : Type z} [AddCommGroup W] [Module K W]
  (T : V →ₗ[K] W) (A : Submodule K V) (S R : Set (Submodule K V))

theorem map_power :
    (power I A).map (tensorMap I T) = power I (A.map T) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply power_le.mpr
    intro x hx
    rw [Submodule.mem_comap,tensorMap_word]
    exact word_mem (fun i => ⟨x i,hx i,rfl⟩)
  apply power_le.mpr
  intro y hy
  choose x hx e using fun i => (Submodule.mem_map.mp (hy i))
  refine ⟨word K x,word_mem hx,?_⟩
  rw [tensorMap_word]
  exact congrArg (word K) (funext e)

theorem tensorMap_range :
    LinearMap.range (tensorMap I T) = power I (LinearMap.range T) := by
  simpa only [power_top,Submodule.map_top] using map_power I T (⊤ : Submodule K V)

theorem map_record :
    (record I S).map (tensorMap I T) = record I ((fun A => A.map T) '' S) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (record_le.mpr ?_)) (record_le.mpr ?_)
  · intro B hB
    apply Submodule.map_le_iff_le_comap.mp
    rw [map_power]
    exact member I (mem_image_of_mem _ hB)
  rintro _ ⟨B,hB,rfl⟩
  rw [← map_power]
  exact Submodule.map_mono (member I hB)

theorem record_union :
    record I (S ∪ R) = record I S ⊔ record I R := by
  refine le_antisymm (record_le.mpr ?_) (sup_le ?_ ?_)
  · rintro B (h|h)
    · exact (member I h).trans le_sup_left
    exact (member I h).trans le_sup_right
  · exact record_le.mpr fun _ h => member I (Or.inl h)
  exact record_le.mpr fun _ h => member I (Or.inr h)

end Graviterra.TensorDetection

#print axioms Graviterra.TensorDetection.map_power
#print axioms Graviterra.TensorDetection.tensorMap_range
#print axioms Graviterra.TensorDetection.map_record
#print axioms Graviterra.TensorDetection.record_union
