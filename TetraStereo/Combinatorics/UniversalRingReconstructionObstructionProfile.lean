import TetraStereo.Combinatorics.UniversalRingReconstructionObstructionPair
import TetraStereo.Combinatorics.UniversalRingBoundaryLocalDegree

/-!
# Identical local counts and identical real polynomial data

Throughout this feasible family, even the exact fibers in the ambient
table space coincide. The maxima are attained in every neighborhood
of the regular tetrahedron. The polynomial probes agree for all real
arguments, including those outside the finite sensor grid.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Obstruction
open Universal.Choice.Orbit Universal.Choice.Orbit.Fingerprint Equiv Set Filter Topology
noncomputable section

theorem fiber {Y : Type} {b : Bool} {read : Table I → Y} (h : Faithful (mark b) read)
    (a : I) (t : ℝ) :
    {F | read (ray a t) = read F} = Set.range (fun i => ray i t) :=
  (Set.ext (h _)).trans (orbit_formula b a t)

theorem same_profile {Y Z : Type} {r : Table I → Y} {s : Table I → Z}
    (h : Faithful (mark true) r) (k : Faithful (mark false) s) (A : Set (Table I)) :
    localSizes r (A ∩ family) = localSizes s (A ∩ family) := by
  apply Set.image_congr
  rintro _ ⟨_,a,t,rfl⟩
  rw [fiber h, fiber k]

theorem peak_four {Y : Type} {b : Bool} {read : Table I → Y} (h : Faithful (mark b) read)
    (A : Set (Table I)) (u : A ∈ 𝓝 (table tetra)) :
    IsGreatest (localSizes read (A ∩ family)) 4 := by
  constructor
  · obtain ⟨t,ht,near,_⟩ := nearby A u
    refine ⟨ray 0 t,near 0,?_⟩
    have sub : Set.range (fun i => ray i t) ⊆ A ∩ family := by
      rintro _ ⟨i,rfl⟩
      exact near i
    dsimp only
    rw [fiber h, Set.inter_eq_self_of_subset_right sub, Set.ncard_range_of_injective (separate ht),
      Nat.card_eq_fintype_card]
    rfl
  · rintro _ ⟨_,⟨_,a,t,rfl⟩,rfl⟩
    dsimp only
    rw [fiber h]
    refine (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.finite_univ)).trans_eq (by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]; rfl)

theorem degree {Y : Type} {b : Bool} {read : Table I → Y} (h : Faithful (mark b) read) :
    LocalDegree read family center 4 :=
  ⟨Set.univ, univ_mem, fun A u _ => peak_four h A u⟩

/-- A single such probe returns all permutations as compatible matches.
The free-table hypothesis cannot be omitted from single-probe recovery. -/
theorem all_matches {Y : Type} {b : Bool} {read : Table I → Y} (h : Faithful (mark b) read)
    {E : Table I} (p : E ∈ family) (near : E ∈ Recover.cell (table tetra)) :
    Recover.recover E (Recover.cluster read family (table tetra) E) = Set.univ := by
  obtain ⟨a,t,rfl⟩ := p
  apply Set.eq_univ_of_forall
  intro g
  have hg : Preserved (table tetra) g := by
    intro i j
    simp only [tetra_dist,g.injective.eq_iff]
  refine ⟨(Recover.reflects near g).mpr hg, ⟨_,_,(transport a t g).symm⟩,?_⟩
  exact (Set.ext_iff.mp (fiber h a t) _).mpr ⟨_,(transport a t g).symm⟩

theorem product_formula (b : Bool) (a : I) (t : ℝ) (weight : Table I → ℝ) :
    (∏ g ∈ Probes.perms (mark b), weight (relabel g (ray a t))) =
      ∏ i : I, weight (ray i t) := by
  have mem (g : Perm I) : g ∈ Probes.perms (mark b) ↔ Allowed (mark b) g := by
    simp [Probes.perms]
  refine Finset.prod_bij (fun g _ => g.symm a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro g ag k ak e
    simpa using congrArg Equiv.symm (free ((mem g).mp ag).symm ((mem k).mp ak).symm a e)
  · intro i _
    obtain ⟨g,hg,e⟩ := transitive b i a
    exact ⟨g,(mem g).mpr hg, by simp [← e]⟩
  · exact fun g _ => congrArg weight (transport a t g)

theorem same_polynomial (D : family) (s t : ℝ) :
    probe (Probes.rows (mark true) D.val) s t =
      probe (Probes.rows (mark false) D.val) s t := by
  obtain ⟨a,u,e⟩ := D.property
  let weight := fun F : Table I => s - (code (Probes.row F)).eval t
  rw [← e]
  simp only [probe, Probes.rows, List.map_map, Finset.prod_map_toList, Function.comp_def]
  exact (product_formula true a u weight).trans (product_formula false a u weight).symm

assert_kernel_only fiber
assert_kernel_only same_profile
assert_kernel_only peak_four
assert_kernel_only degree
assert_kernel_only all_matches
assert_kernel_only product_formula
assert_kernel_only same_polynomial

end
end TetraStereo.Combinatorics.RingBoundary.Obstruction
