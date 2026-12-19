import TetraStereo.Combinatorics.UniversalRingReconstructionObstructionRadial

/-!
# Two undirected rings with indistinguishable one-site orbits

Uniform and alternating bond colors on the same four-cycle give
dihedral and Klein symmetry at the regular tetrahedron. Their allowed
group orders differ by a factor of two, as do their stabilizer orders
at every noncentral point of the one-site radial family. Their orbits
as sets of labelled distance tables agree throughout the family.
We compare equality relations, not values in different sensor grids.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Obstruction.Undirected
open Universal.Choice.Orbit Equiv Set
noncomputable section

def plain : Marking I where
  kind _ := 0
  bond i j := if i+1 = j ∨ j+1 = i then 1 else 0

theorem skeleton_plain : Scan.Skeleton plain := by
  unfold Scan.Skeleton
  decide

theorem undirected : (∀ i j, plain.bond i j = plain.bond j i) ∧
    (∀ i j, (mark false).bond i j = (mark false).bond j i) := by decide

theorem colors : ∀ i j, plain.kind i = (mark false).kind j ∧
    (plain.bond i j = if (mark false).bond i j = 0 then 0 else 1) := by decide

theorem forget {g : Perm I} (h : Allowed (mark false) g) : Allowed plain g := by
  refine ⟨fun _ => rfl, fun i j => ?_⟩
  rw [(colors _ _).2, h.2, (colors i j).2]

def turn (x : I × Bool) (i : I) : I := if x.2 then x.1 - i else x.1 + i

def symmetry (x : I × Bool) : Perm I :=
  if x.2 then ⟨fun i => x.1-i, fun i => x.1-i,
    fun _ => sub_sub_cancel _ _, fun _ => sub_sub_cancel _ _⟩ else Equiv.addLeft x.1

theorem action (x : I × Bool) (i : I) : symmetry x i = turn x i := by
  rcases x with ⟨k, _|_⟩ <;> rfl

private theorem admissible : ∀ x i j, plain.bond (turn x i) (turn x j) = plain.bond i j := by
  decide

theorem dihedral : Probes.perms plain = Finset.univ.image symmetry := by
  ext g
  simp only [Probes.perms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    have adj (i j) : UniversalStereo.MolMirror.cycle i j (g i) (g j) = true := by
      apply decide_eq_true
      intro e
      apply (skeleton_plain _ _).mp
      rw [h.2 i j]
      exact (skeleton_plain i j).mpr (.inl e)
    rcases UniversalStereo.MolMirror.cycle_maps g adj with f|r
    · exact ⟨(g 0,false), Equiv.ext (fun i => (f i).symm)⟩
    exact ⟨(g 0,true), Equiv.ext (fun i => (r i).symm)⟩
  rintro ⟨x,rfl⟩
  refine ⟨fun _ => rfl, fun i j => ?_⟩
  rw [action, action, admissible]

private theorem distinct : ∀ x y, turn x 0 = turn y 0 → turn x 1 = turn y 1 → x = y := by
  decide

theorem eight : (Probes.perms plain).card = 8 := by
  have inj : Function.Injective symmetry := by
    intro x y e
    apply distinct x y <;> rw [← action, ← action, e]
  rw [dihedral, Finset.card_image_of_injective _ inj, Finset.card_univ]
  rfl

/-- All six unordered pairs have squared distance at least eight. -/
theorem distances (a : I) (t : ℝ) (i j : I) (ne : i ≠ j) : 8 ≤ ray a t (i,j) := by
  rw [ray_formula, if_neg ne]
  split
  · nlinarith [sq_nonneg t, sq_nonneg (t^2)]
  exact le_rfl

theorem injective (a : I) (t : ℝ) : Function.Injective (pose a t) := by
  intro i j eq
  by_contra ne
  have bad := distances a t i j ne
  norm_num [ray,table,eq] at bad

theorem stable_plain : Stable plain family := by
  rintro g _ _ ⟨a,t,rfl⟩
  exact ⟨_, _, (transport a t g).symm⟩

theorem orbit_plain (a : I) (t : ℝ) :
    orbit plain (ray a t) = Set.range (fun i => ray i t) := by
  ext D
  constructor
  · rintro ⟨g, _, rfl⟩
    exact ⟨_, (transport a t g).symm⟩
  intro h
  obtain ⟨g, ag, eq⟩ := (Set.ext_iff.mp (orbit_formula false a t) D).mpr h
  exact ⟨g, forget ag, eq⟩

theorem one_site (D : family) : orbit plain D.val = orbit (mark false) D.val := by
  obtain ⟨a,t,e⟩ := D.property
  rw [← e, orbit_plain, orbit_formula]

theorem center_orders :
    (fixes plain family center).card = 8 ∧ (fixes (mark false) family center).card = 4 := by
  have eq : fixes plain family center = Probes.perms plain := by
    ext g
    have p : Preserved center.val g := by
      intro i j
      change table tetra (g i,g j) = table tetra (i,j)
      simp only [tetra_dist, g.injective.eq_iff]
    simp [mem_fixes, Probes.perms, p]
  rw [eq, eight, center_fixes, four]
  exact ⟨rfl,rfl⟩

theorem outer_orders (a : I) {t : ℝ} (h : t ≠ 0) :
    (fixes plain family (point a t)).card = 2 ∧
    (fixes (mark false) family (point a t)).card = 1 := by
  have count := label_formula plain family (orbit_faithful plain) (point a t)
  have labels : labelCount (orbit plain) (orbit plain (point a t).val) = 4 := by
    have eq : {E | orbit plain E = orbit plain (point a t).val} = orbit plain (ray a t) := by
      ext E
      rw [mem_setOf_eq, eq_comm, orbit_faithful plain]
      rfl
    rw [labelCount, eq, orbit_plain, Set.ncard_range_of_injective (separate h),
      Nat.card_eq_fintype_card]
    rfl
  rw [labels, show groupList plain = Probes.perms plain from rfl, eight] at count
  rw [outer_fixes _ _ h, Finset.card_singleton]
  exact ⟨by omega,rfl⟩

variable {Y Z : Type} {r : Table I → Y} {s : Table I → Z}

theorem same_fiber (h : Faithful plain r) (k : Faithful (mark false) s) (D : family) :
    {E | r D.val = r E} = {E | s D.val = s E} :=
  (Set.ext (h D.val)).trans ((one_site D).trans (Set.ext (k D.val)).symm)

theorem same_sizes (h : Faithful plain r) (k : Faithful (mark false) s) (B : Set (Table I)) :
    localSizes r (B ∩ family) = localSizes s (B ∩ family) := by
  apply Set.image_congr
  intro D d
  rw [same_fiber h k ⟨D,d.2⟩]

theorem degree_plain (h : Faithful plain r) : LocalDegree r family center 4 := by
  refine ⟨Set.univ, Filter.univ_mem, fun B u _ => ?_⟩
  rw [same_sizes h (orbit_faithful (mark false))]
  exact peak_four (orbit_faithful _) B u

theorem both_gain : Emerges plain family center ∧ Emerges (mark false) family center := by
  refine ⟨?_, emerges false⟩
  have h := orbit_faithful plain
  obtain ⟨_,k,_,_,_,_,ld,e⟩ := constrained_degree plain family h stable_plain center
  rw [e, localDegree_unique family center ld (degree_plain h)]
  decide

theorem two_sites (h : Faithful plain r) (k : Faithful (mark false) s) {t : ℝ} (ht : t ≠ 0) :
    r (double 0 1 t) = r (double 1 2 t) ∧ s (double 0 1 t) ≠ s (double 1 2 t) := by
  rw [double_iff h ht, ne_eq, physical_pair k ht]
  refine ⟨⟨symmetry (1,false), ?_, rfl, rfl⟩, (distinguishes ht).2⟩
  exact ⟨fun _ => rfl, fun i j => by rw [action, action, admissible]⟩

assert_kernel_only skeleton_plain
assert_kernel_only undirected
assert_kernel_only colors
assert_kernel_only forget
assert_kernel_only action
assert_kernel_only dihedral
assert_kernel_only eight
assert_kernel_only distances
assert_kernel_only injective
assert_kernel_only stable_plain
assert_kernel_only orbit_plain
assert_kernel_only one_site
assert_kernel_only center_orders
assert_kernel_only outer_orders
assert_kernel_only same_fiber
assert_kernel_only same_sizes
assert_kernel_only degree_plain
assert_kernel_only both_gain
assert_kernel_only two_sites

end
end TetraStereo.Combinatorics.RingBoundary.Obstruction.Undirected
