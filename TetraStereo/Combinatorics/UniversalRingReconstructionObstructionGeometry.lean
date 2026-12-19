import TetraStereo.Combinatorics.UniversalRingReconstructionObstruction
import TetraStereo.Combinatorics.UniversalRingBoundaryBranch

/-!
# One feasible family with identical orbits under two different actions

Start at a regular tetrahedron. Move one site outward by scaling its
position about the center by 1 + t². Three squared distances remain
eight, and the three incident to the moving site increase equally.
Every allowed group element acts only through the new location of this
distinguished site. The full orbit of distance tables is identical for
the two markings throughout this restricted family.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Obstruction
open Universal.Choice.Orbit Equiv HexagonStrip Set Filter Topology
open scoped InnerProductSpace
noncomputable section

def tetra : I → V :=
  ![!₂[1,1,1], !₂[1,-1,-1], !₂[-1,1,-1], !₂[-1,-1,1]]

theorem gram (i j : I) : ⟪tetra i, tetra j⟫_ℝ = if i = j then 3 else -1 := by
  rw [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;> norm_num [tetra, Fin.sum_univ_succ]

private theorem len (i : I) : ‖tetra i‖ ^ 2 = 3 := by
  rw [← real_inner_self_eq_norm_sq, gram, if_pos rfl]

private theorem pair (i j : I) (h : i ≠ j) (x y : ℝ) :
    ‖x • tetra i - y • tetra j‖ ^ 2 = 3*x^2 + 2*x*y + 3*y^2 := by
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, gram, if_neg h,
    norm_smul, norm_smul, mul_pow, mul_pow, len, len, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  ring

def pose (a : I) (t : ℝ) (i : I) := (if i = a then 1+t^2 else 1) • tetra i

def ray (a : I) (t : ℝ) := table (pose a t)

theorem ray_formula (a : I) (t : ℝ) (i j : I) :
    ray a t (i,j) = if i = j then 0 else if i = a ∨ j = a then
      8 + 8*t^2 + 3*t^4 else 8 := by
  by_cases h : i = j
  · subst j
    simp [ray, table]
  simp only [ray, table, pose, pair i j h, if_neg h]
  by_cases hi : i = a
  · have hj : j ≠ a := fun e => h (hi.trans e.symm)
    simp [hi,hj]
    ring
  by_cases hj : j = a <;> simp [hi,hj] <;> ring

theorem ray_zero (a : I) : ray a 0 = table tetra := by
  have e : pose a 0 = tetra := by funext i; simp [pose]
  rw [ray, e]

theorem tetra_dist (i j : I) : table tetra (i,j) = if i = j then 0 else 8 := by
  rw [← ray_zero 0, ray_formula]
  simp

theorem along (a : I) : Continuous (ray a) := by
  change Continuous (table ∘ pose a)
  apply continuous_table.comp
  apply continuous_pi
  intro i
  by_cases h : i = a <;> simp [pose,h] <;> fun_prop

private theorem third : ∀ a b : I, ∃ c, c ≠ a ∧ c ≠ b := by decide

theorem separate {t : ℝ} (h : t ≠ 0) : Function.Injective (fun a => ray a t) := by
  intro a b e
  by_contra ne
  obtain ⟨c, ha, hb⟩ := third a b
  have d := congrFun e (c,a)
  simp only [ray_formula, if_neg ha, or_true, if_true, hb, ne, or_self, if_false] at d
  nlinarith [sq_pos_of_ne_zero h, sq_nonneg (t^2)]

theorem transport (a : I) (t : ℝ) (g : Perm I) :
    relabel g (ray a t) = ray (g.symm a) t := by
  funext ⟨i,j⟩
  simp only [relabel, ray_formula, g.injective.eq_iff, g.eq_symm_apply]

def family : Set (Table I) := {D | ∃ a t, ray a t = D}

def point (a : I) (t : ℝ) : family := ⟨ray a t, a, t, rfl⟩
def center : family := ⟨table tetra, 0, 0, ray_zero 0⟩

theorem stable (b : Bool) : Stable (mark b) family := by
  rintro g _ _ ⟨a,t,rfl⟩
  exact ⟨_, _, (transport a t g).symm⟩

theorem orbit_formula (b : Bool) (a : I) (t : ℝ) :
    orbit (mark b) (ray a t) = Set.range (fun i => ray i t) := by
  ext D
  constructor
  · rintro ⟨g, _, rfl⟩
    exact ⟨_, (transport a t g).symm⟩
  rintro ⟨i,rfl⟩
  obtain ⟨g, hg, e⟩ := transitive b i a
  exact ⟨g, hg, by rw [transport, ← e, Equiv.symm_apply_apply]⟩

theorem same_orbit (D : family) : orbit (mark true) D.val = orbit (mark false) D.val := by
  obtain ⟨a,t,e⟩ := D.property
  rw [← e, orbit_formula, orbit_formula]

theorem center_fixes (b : Bool) :
    fixes (mark b) family center = Probes.perms (mark b) := by
  ext g
  have p : Preserved center.val g := by
    intro i j
    change table tetra (g i,g j) = table tetra (i,j)
    simp only [tetra_dist, g.injective.eq_iff]
  simp [mem_fixes, Probes.perms, p]

theorem outer_fixes (b : Bool) (a : I) {t : ℝ} (h : t ≠ 0) :
    fixes (mark b) family (point a t) = {1} := by
  ext g
  rw [mem_fixes, Finset.mem_singleton]
  constructor
  · rintro ⟨ag,p⟩
    have e : relabel g (ray a t) = ray a t := (relabel_iff _ _).mpr p
    rw [transport] at e
    have same : g.symm = 1 := free ag.symm (Allowed.refl _) a (separate h e)
    simpa using congrArg Equiv.symm same
  rintro rfl
  exact ⟨Allowed.refl _, fun _ _ => rfl⟩

theorem same_count (D : family) :
    (fixes (mark true) family D).card = (fixes (mark false) family D).card := by
  obtain ⟨a,t,e⟩ := D.property
  by_cases h : t = 0
  · have d : D = center := Subtype.ext (e.symm.trans (h ▸ ray_zero a))
    rw [d, center_fixes, center_fixes, four, four]
  have d : D = point a t := Subtype.ext e.symm
  rw [d, outer_fixes _ _ h, outer_fixes _ _ h]

theorem emerges (b : Bool) : Emerges (mark b) family center := by
  rw [← boundary_iff, frontier, Set.mem_diff, center_fixes, four]
  refine ⟨?_, fun h => ?_⟩
  · have ct : Continuous (point 0) := (along 0).subtype_mk _
    have e : point 0 0 = center := Subtype.ext (ray_zero 0)
    rw [← e, mem_closure_iff]
    intro U u hu
    have near : ∀ᶠ t : ℝ in 𝓝 0, point 0 t ∈ U := ct.continuousAt (u.mem_nhds hu)
    obtain ⟨t,hU,ht⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      eventually_mem_nhdsWithin).exists
    refine ⟨_, hU, ?_⟩
    change (fixes (mark b) family (point 0 t)).card < 4
    rw [outer_fixes _ _ (ne_of_gt ht), Finset.card_singleton]
    decide
  · have lt := interior_subset h
    change (fixes (mark b) family center).card < 4 at lt
    rw [center_fixes, four] at lt
    exact lt_irrefl _ lt

assert_kernel_only gram
assert_kernel_only ray_formula
assert_kernel_only ray_zero
assert_kernel_only tetra_dist
assert_kernel_only along
assert_kernel_only separate
assert_kernel_only transport
assert_kernel_only stable
assert_kernel_only orbit_formula
assert_kernel_only same_orbit
assert_kernel_only center_fixes
assert_kernel_only outer_fixes
assert_kernel_only same_count
assert_kernel_only emerges

end
end TetraStereo.Combinatorics.RingBoundary.Obstruction
