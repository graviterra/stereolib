import TetraStereo.Combinatorics.UniversalMolClarTorCostCycles

/-! # The exact computational support from four-site laws

In the completed sector, simultaneous defects of Q and R cost
only four core sites. Simultaneous satisfaction of Q and R is
excluded by the two-triple identity. Returning to the original
law gives precisely P or the exclusive alternative Q versus R.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Circle (pStar qStar rStar)
variable {h i n : ℕ}

variable {j : Fin h} {p q : Weight h} {x : Torus.State h}

theorem one_drawing (e : TestsOn (core j) (fill j p) (fill j q))
    (u : ∀ x, 0 ≤ p x) (v : ∀ x, 0 ≤ q x) (s : Exact j p) (m : fill j q x ≠ 0) :
    obeys j qStar x ∨ obeys j rStar x := by
  have k := fill_fixed m
  by_contra! n
  obtain ⟨a,t⟩ := not_forall.mp n.1
  obtain ⟨b,r⟩ := not_forall.mp n.2
  have d : ¬common a := fun f => t (k a f)
  have f : ¬common b := by
    intro f
    have w := k b f
    rw [bondOK,f] at w
    exact r w
  obtain ⟨aa,qa,_⟩ := geometry.1 _ d
  obtain ⟨bb,_,rb⟩ := geometry.1 _ f
  have y := two_bad e (fill_nonneg u _) (fill_nonneg v _) (target_in j qa) (source_in j aa)
    (target_in j rb) (source_in j bb)
    (fun z g => (fill_branch s g).1.imp (· a) (· b)) x m
  exact r (y.resolve_left t)

theorem single_drawing (e : TestsOn (core j) (fill j p) (fill j q))
    (u : ∀ x, 0 ≤ p x) (v : ∀ x, 0 ≤ q x) (s : Exact j p) (m : fill j q x ≠ 0) :
    branchOK j x := by
  have z : Absent (fill j p) (flatCycles j) := by
    intro y h
    by_contra n
    have b := fill_branch s n
    exact b.2 (both_of_flat h b.1)
  have w : Absent (fill j q) (flatCycles j) := by
    apply (absent_iff (fill_nonneg v _)).mp
    rw [← flat_match e]
    exact (absent_iff (fill_nonneg u _)).mpr z
  exact ⟨one_drawing e u v s m,fun g => m (w x (flat_of_both g.1 g.2))⟩

theorem support_rival {A : Ens (Label h) i} {B : Ens (Torus.State h) n}
    (wa : Balance (Torus.prepare A)) (wb : Balance B)
    (t : TestsOn univ (law (Torus.prepare A)) (law B)) (j : Fin h) : Exact j (law B) := by
  intro x m
  have b := broad_rival t j
  have s := exact_code j A
  have g := core_tests wa wb s.broad b t
  apply or_iff_not_imp_left.mpr
  intro d
  exact single_drawing g (law_nonneg _) (law_nonneg _) s (by rwa [fill_keep wb b d])

assert_kernel_only one_drawing
assert_kernel_only single_drawing
assert_kernel_only support_rival
end
end TetraStereo.Clar.TorCost.Locality
