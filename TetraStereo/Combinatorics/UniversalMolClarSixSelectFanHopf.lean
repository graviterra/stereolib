import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanTransfer

/-! # Hopf–Stiefel obstruction for separately odd continuous maps
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

open Metric
variable {J K I : Type*} [Fintype J] [Fintype K] [Fintype I]
  {F : Space J × Space K → Space I} {p q : ℕ}

/-- A direct cubical proof. The two spheres use the sup norm. -/
theorem hopf_stiefel (a : Fintype.card J = p+1) (b : Fintype.card K = q+1)
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0) (d : Fintype.card I ≤ p+q)
    (c : ContinuousOn F (duo J K))
    (l : ∀ z ∈ duo J K, F (-z.1,z.2) = -F z)
    (t : ∀ z ∈ duo J K, F (z.1,-z.2) = -F z) :
    ∃ z ∈ duo J K, F z = 0 := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  by_contra! n
  haveI : Nonempty I := by
    by_contra! e
    obtain ⟨z,h⟩ := duo_live J K
    exact n z h (funext (fun i => (e.false i).elim))
  obtain ⟨N,m,h⟩ := to_guard c n l t
  exact d.not_gt (h.obstruction m a b r)

theorem odd_zero (a : Fintype.card J = p+1) (b : Fintype.card K = q+1)
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0) (d : Fintype.card I ≤ p+q)
    (c : Continuous F)
    (l : ∀ x y, F (-x,y) = -F (x,y))
    (t : ∀ x y, F (x,-y) = -F (x,y)) :
    ∃ x ≠ (0 : Space J), ∃ y ≠ (0 : Space K), F (x,y) = 0 := by
  obtain ⟨⟨x,y⟩,⟨h,g⟩,v⟩ :=
    hopf_stiefel a b r d c.continuousOn (fun _ _ => l _ _) (fun _ _ => t _ _)
  refine ⟨x,?_,y,?_,v⟩
  · exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp h).trans_ne one_ne_zero)
  exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp g).trans_ne one_ne_zero)

assert_kernel_only hopf_stiefel
assert_kernel_only odd_zero
end
end TetraStereo.Clar.Six.Fan
