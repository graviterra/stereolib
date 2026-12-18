import TetraStereo.Combinatorics.UniversalMolClarPhysicalFanRows50

/-! # Every two spokes suffice without a separate computational table

The two overlapping X pairs first reconstruct the Z distribution
from their spectator labels. The partial triangular certificates
then recover all 39 coordinates of the remaining difference.
-/
namespace TetraStereo.Clar.Physical.Tile.Fan
open Finset Quantum Patch50 MvPolynomial
open scoped Classical
noncomputable section

variable {i j : Site} {r s : ℕ} {A : Ens (Bits Idx) r} {B : Ens (Bits Idx) s}

theorem solved (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1)
    {w : Test → ℂ} (g : portrait A - portrait B = kernelForm w)
    {k : Fin (rate i)} (d : Probe.Joint A B i (leaf i k)) :
    ∀ t, recovers i k t → w t = 0 := by
  apply solve_below (valid i k)
  intro t _
  rw [←g]
  apply pivot_read ha ma hb mb _ t
  exact fun l => d (labels _ _ _ l)

theorem recovers_all (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1)
    {k l : Fin (rate i)} (h : k ≠ l)
    (x : Probe.Joint A B i (leaf i k)) (y : Probe.Joint A B i (leaf i l)) : Tables A B := by
  have e := Probe.joint_z (Probe.drawn ha) (Probe.drawn hb)
    (certified i k).1 (certified i l).1 ((injective i).ne h) x y
  have f := subtract_generated (Six.portrait_generated ha) (Six.portrait_generated hb)
  have z (u) : eval (pt u) (Six.portrait A - Six.portrait B) = 0 := by
    rw [map_sub,Six.portrait_z,Six.portrait_z,e,sub_self]
  obtain ⟨w,g⟩ := kernel_coordinates f z
  rw [portrait_eq,portrait_eq] at g
  have n (t) : w t = 0 :=
    (coverage i k l h t).elim (solved ha ma hb mb g x t) (solved ha ma hb mb g y t)
  apply (tables_iff Patch50.chart ha ma hb mb).mpr
  rw [←sub_eq_zero,g]
  simp [kernelForm,n]

theorem blocks (h : i ≠ j) {t : Fin 7} (m : ¬survives (certificates t) i j) :
    Probe.Joint (first t) (second t) i j := by
  by_contra d
  have v := ((equal (examples t)).multipartite h).mp (mt variation_zero.mp d)
  have k := checked t
  refine m ⟨color_eq k v.1,fun u => v.2 ?_⟩
  exact (rooted k i).trans (u.symm ▸ (rooted k j).symm)

theorem obstruction (h : i ≠ j) (n : ¬SufficientPair G.edge i j) :
    ∃ k : Fin (rate i), Probe.Joint (first (guard i k)) (second (guard i k)) i j := by
  obtain ⟨k,u⟩ := not_forall.mp (mt (sufficient i j) (mt (criterion h).mpr n))
  exact ⟨k,blocks h u⟩

theorem forbidden (i : Site) (k : Fin (rate i)) :
    ¬SufficientPair G.edge i (leaf i k) :=
  fun h => (certified i k).2 ((criterion (certified i k).1).mp h (guard i k))

assert_kernel_only recovers_all
assert_kernel_only obstruction
assert_kernel_only forbidden
end
end TetraStereo.Clar.Physical.Tile.Fan
