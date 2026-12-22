import TetraStereo.Gaussian.TensorDetectionSharp
import Mathlib.LinearAlgebra.StdBasis

/-!
# Graviterra — two different maximal antichains with every lower degree equal

The change of basis uses addition and subtraction alone, so the example
also works in characteristic two. Both families have exactly m maximal
members. They differ first at degree m.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Set Function Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {J : Type w} (e : Basis J K V)

def twist (f : V →ₗ[K] K) (v : V) (h : f v = 0) : V ≃ₗ[K] V where
  toFun x := x + f x • v
  invFun x := x - f x • v
  map_add' x y := by rw [map_add,add_smul,add_add_add_comm]
  map_smul' a x := by rw [map_smul,smul_add,smul_assoc]; rfl
  left_inv x := by
    dsimp only
    rw [map_add,map_smul,h,smul_zero,add_zero,add_sub_cancel_right]
  right_inv x := by
    dsimp only
    rw [map_sub,map_smul,h,smul_zero,sub_zero,sub_add_cancel]

theorem different {p q : J} (ne : p ≠ q) :
    ∃ d : Basis J K V, walls d ≠ walls e := by
  have h : e.coord p (e q) = 0 := (wall_mem e q p).mpr ne.symm
  let d := e.map (twist (e.coord p) (e q) h)
  have a : d q = e q := by
    change e q + e.coord p (e q) • e q = e q
    rw [h,zero_smul,add_zero]
  have b : d p = e p + e q := by
    change e p + e.coord p (e p) • e q = _
    simp
  refine ⟨d,?_⟩
  intro eq
  obtain ⟨j,hj⟩ := eq.subset (show wall d q ∈ walls d from mem_range_self _)
  have r : q = j := by
    by_contra bad
    have wrong := (wall_mem e q j).mpr bad
    rw [hj,← a] at wrong
    exact (wall_mem d q q).mp wrong rfl
  subst j
  have mem := (wall_mem d p q).mpr ne
  rw [← hj,b] at mem
  change e.coord q (e p + e q) = 0 at mem
  have z : e.coord q (e p) = 0 := (wall_mem e p q).mpr ne
  rw [map_add,z,zero_add] at mem
  exact (wall_mem e q q).mp mem rfl

theorem two_families (K : Type u) [Field K] (m : ℕ) (hm : 2 ≤ m) :
    ∃ S T : Set (Submodule K (Fin m → K)), S.Finite ∧ T.Finite ∧
      peaks S = S ∧ peaks T = T ∧ S.ncard = m ∧ T.ncard = m ∧ S ≠ T ∧
      (∀ n : ℕ, n < m → record (Fin n) S = record (Fin n) T) ∧
      record (Fin m) S ≠ record (Fin m) T := by
  let e := Pi.basisFun K (Fin m)
  let p : Fin m := ⟨0,by omega⟩
  let q : Fin m := ⟨1,by omega⟩
  have ne : p ≠ q := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨d,h⟩ := different e ne
  have fin (b : Basis (Fin m) K (Fin m → K)) : (walls b).Finite := finite_range _
  have size (b : Basis (Fin m) K (Fin m → K)) : (peaks (walls b)).ncard = m :=
    (walls_size b).trans (Fintype.card_fin _)
  have base (b : Basis (Fin m) K (Fin m → K)) : Based (walls b) :=
    based (fin b) ⟨wall b p,mem_range_self _⟩
  refine ⟨walls d,walls e,fin d,fin e,peaks_walls d,peaks_walls e,?_,?_,h,?_,?_⟩
  · rw [← peaks_walls,size]
  · rw [← peaks_walls,size]
  · intro n hn
    have l : Fintype.card (Fin n) < Fintype.card (Fin m) := by simpa using hn
    rw [walls_full d l,walls_full e l]
  intro k
  have r := (degree_eq (base d) (base e) (size d).le (size e).le).mp k
  rw [peaks_walls,peaks_walls] at r
  exact h r

end Graviterra.TensorDetection

#print axioms Graviterra.TensorDetection.different
#print axioms Graviterra.TensorDetection.two_families
