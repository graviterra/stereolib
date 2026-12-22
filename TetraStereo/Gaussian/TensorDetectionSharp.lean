import TetraStereo.Gaussian.TensorDetection
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Graviterra — exact threshold for the coordinate hyperplanes

In every field, a basis word using fewer slots than basis vectors
omits a letter. The full span therefore passes every smaller degree.
At the number of basis vectors, the whole space fails the test.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Set Function Module
universe u v w z
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {I : Type w} [Fintype I] {J : Type z} (e : Basis J K V)

def wall (j : J) := LinearMap.ker (e.coord j)
def walls := range (wall e)

theorem wall_mem (i j : J) : e i ∈ wall e j ↔ i ≠ j := by
  change e.coord j (e i) = 0 ↔ i ≠ j
  classical
  by_cases eq : i = j
  · simp [eq]
  simp [Basis.coord_apply,Basis.repr_self,eq,Ne.symm eq]

theorem wall_le {i j : J} (h : wall e i ≤ wall e j) : i = j := by
  by_contra ne
  exact ((wall_mem e j j).mp (h ((wall_mem e j i).mpr (Ne.symm ne)))) rfl

theorem wall_injective : Injective (wall e) := fun _ _ h => wall_le e h.le

theorem peaks_walls : peaks (walls e) = walls e := by
  refine Subset.antisymm peaks_sub ?_
  rintro _ ⟨i,rfl⟩
  refine ⟨mem_range_self i,?_⟩
  rintro _ ⟨j,rfl⟩ le
  rw [wall_le e le]

variable [Fintype J]

theorem walls_size : (peaks (walls e)).ncard = Fintype.card J := by
  rw [peaks_walls,walls,ncard_range_of_injective (wall_injective e),Nat.card_eq_fintype_card]

theorem walls_full (h : Fintype.card I < Fintype.card J) :
    record I (walls e) = ⊤ := by
  let P := record I (walls e)
  have vanish : P.mkQ.compMultilinearMap (word K) = 0 := by
    apply Basis.ext_multilinear (ιM := fun _ => J) (fun _ => e)
    intro v
    have bad : ¬ Surjective v := fun hv => h.not_ge (Fintype.card_le_of_surjective v hv)
    obtain ⟨j,hj⟩ := not_forall.mp bad
    change P.mkQ (word K (fun i => e (v i))) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact member I (show wall e j ∈ walls e from mem_range_self j)
      (word_mem (fun i => (wall_mem e _ _).mpr fun eq => hj ⟨i,eq⟩))
  rw [← power_top I]
  apply le_antisymm
  · rw [power_top]
    exact le_top
  apply power_le.mpr
  intro x _
  exact (Submodule.Quotient.mk_eq_zero P).mp (MultilinearMap.congr_fun vanish x)

theorem walls_proper [Nonempty J] (h : Fintype.card J ≤ Fintype.card I) :
    record I (walls e) ≠ ⊤ := by
  intro eq
  have hf : (walls e).Finite := finite_range _
  have ne : (walls e).Nonempty := range_nonempty _
  have le : (walls e).ncard ≤ Fintype.card I := by
    rw [← peaks_walls,walls_size]
    exact h
  have a : power I (⊤ : Submodule K V) ≤ record I (walls e) := by rw [eq]; exact le_top
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (detect hf ne le).mp a
  exact (wall_mem e j j).mp (hj Submodule.mem_top) rfl

theorem sharp [Nonempty J] : record I (walls e) = ⊤ ↔ Fintype.card I < Fintype.card J :=
  ⟨fun eq => lt_of_not_ge fun le => walls_proper e le eq,walls_full e⟩

end Graviterra.TensorDetection

#print axioms Graviterra.TensorDetection.peaks_walls
#print axioms Graviterra.TensorDetection.walls_size
#print axioms Graviterra.TensorDetection.sharp
