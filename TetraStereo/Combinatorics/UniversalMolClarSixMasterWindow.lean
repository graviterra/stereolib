import TetraStereo.Combinatorics.UniversalMolClarSixMasterRay

/-! # Keeping all primary deletions valid under a small displacement
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {T : Finset ℂ} {n r : ℕ} {x : ℝ}

def permitted (n : ℕ) (T : Finset ℂ) :=
  {z | RealSection (n+1) (insert z (folded n T))} ∩
  {z | ∀ j : upright n, Pencil (n+1) (insert z ((folded n T).erase j.val))}

theorem permitted_open (n : ℕ) (T : Finset ℂ) : IsOpen (permitted n T) := by
  unfold permitted
  apply (insert_open _ _).inter
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun _ => extra_open _ _

theorem permitted_ray (w : Seed r T) (e : n ≤ 2*r) (a : 0 < x) (b : x < 1) :
    ray x ∈ permitted n T := by
  let D := insert (ray x) (upright n)
  have l : Line D := ray_line _ a
  have c : D.card = n+1 := by rw [card_insert_of_notMem (ray_new _ b),upright_card]
  have u : insert (ray x) (folded n T) = D ∪ T.image root := by
    rw [folded,←insert_union]
  constructor
  · change RealSection (n+1) (insert (ray x) (folded n T))
    rw [u]
    exact l.section c.ge w.above w.flex (by omega)
  intro j
  have m : j.val ∈ D := mem_insert_of_mem j.property
  have y : ray x ≠ j.val := fun q => ray_new _ b (q.symm ▸ j.property)
  rw [←erase_insert_of_ne y,u,erase_union_distrib,
    erase_eq_of_notMem (disjoint_left.mp (l.disjoint w.above) m)]
  exact (l.erase _).pencil (by rw [card_erase_of_mem m,c];omega)
    w.above w.flex (by omega)

assert_kernel_only permitted_open
assert_kernel_only permitted_ray
end
end TetraStereo.Clar.Six.Master
