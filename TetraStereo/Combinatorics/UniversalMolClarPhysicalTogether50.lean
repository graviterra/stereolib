import TetraStereo.Combinatorics.UniversalMolClarPhysicalSeven50

/-! # Joint sufficiency for every two of the seven failing settings -/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Patch50 MvPolynomial
open scoped Classical
noncomputable section

variable {r s : ℕ} {A : Ens (Bits Idx) r} {B : Ens (Bits Idx) s}

def Know (A : Ens (Bits Idx) r) (B : Ens (Bits Idx) s) (t : Fin 7) :=
  Probe.Joint A B (rivals t).1 (rivals t).2

theorem resolved (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1)
    {w : Test → ℂ} (g : portrait A - portrait B = kernelForm w)
    {t : Fin 7} (d : Know A B t) : ∀ k, covered t k → w k = 0 := by
  apply solve_below (covered_at t)
  intro k _
  rw [←g]
  apply pivot_read ha ma hb mb _ k
  exact fun l => d (labels _ _ _ l)

theorem together (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1) (e : SameZ A B)
    {t u : Fin 7} (h : t ≠ u) (v : Know A B t) (y : Know A B u) : Tables A B := by
  have f := subtract_generated (Six.portrait_generated ha) (Six.portrait_generated hb)
  have z (x) : eval (pt x) (Six.portrait A - Six.portrait B) = 0 := by
    rw [map_sub,Six.portrait_z,Six.portrait_z,e,sub_self]
  obtain ⟨w,g⟩ := kernel_coordinates f z
  rw [portrait_eq,portrait_eq] at g
  have n (k) : w k = 0 :=
    (jointly t u h k).elim (resolved ha ma hb mb g v k) (resolved ha ma hb mb g y k)
  apply (tables_iff Patch50.chart ha ma hb mb).mpr
  rw [←sub_eq_zero,g]
  simp [kernelForm,n]

theorem no_common_failure {t u : Fin 7}
    (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1) (e : SameZ A B)
    (n : ¬Tables A B) (v : Know A B t) (y : Know A B u) : t = u :=
  by_contra fun h => n (together ha ma hb mb e h v y)

assert_kernel_only resolved
assert_kernel_only together
assert_kernel_only no_common_failure
end
end TetraStereo.Clar.Physical.Tile
