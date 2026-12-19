import TetraStereo.Combinatorics.UniversalRingReconstructionObstructionProfile

/-!
# A realizable two-site query recovers the missing action

A second experiment enlarges the single-site family. Apply radial
increments t² and 2t² simultaneously to an ordered pair, adding them
when both targets coincide. The ordinary single-table sensor on those
placements supplies the joint comparison, without a marking supplied
to the decoder. All the required placements can be arbitrarily close
to the same regular tetrahedron.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Obstruction
open Universal.Choice.Orbit Equiv HexagonStrip Set Filter Topology
noncomputable section

def radial (r : I → ℝ) := table (fun i => r i • tetra i)

theorem radial_pair (r : I → ℝ) (i j : I) (ne : i ≠ j) :
    radial r (i,j) = 3*(r i)^2 + 2*r i*r j + 3*(r j)^2 := by
  change ‖r i • tetra i - r j • tetra j‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, gram, ne, Ne.symm ne,
    if_false, if_true]
  ring

private theorem larger {r s : I → ℝ} (hr : ∀ i, 0 < r i) {i j : I} (ne : i ≠ j)
    (hi : r i < s i) (hj : r j ≤ s j) : radial r (i,j) < radial s (i,j) := by
  rw [radial_pair _ _ _ ne, radial_pair _ _ _ ne]
  have a : (r i)^2 < (s i)^2 := pow_lt_pow_left₀ hi (hr i).le (by decide)
  have b : (r j)^2 ≤ (s j)^2 := pow_le_pow_left₀ (hr j).le hj 2
  have c := mul_le_mul hi.le hj (hr j).le ((hr i).trans hi).le
  linarith

private theorem two_others : ∀ i : I, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide

/-- An increase at one site forces a decrease at every other site
if all pair distances remain equal. Two decreases contradict equality. -/
theorem radial_injective {r s : I → ℝ} (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (eq : radial r = radial s) : r = s := by
  have cannot {u v : I → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
      (e : radial u = radial v) (i : I) : ¬ u i < v i := by
    intro hi
    have down (j : I) (h : i ≠ j) : v j < u j :=
      lt_of_not_ge fun le => (larger hu h hi le).ne (congrFun e (i,j))
    obtain ⟨j,k,hj,hk,n⟩ := two_others i
    exact (larger hv n (down j hj) (down k hk).le).ne (congrFun e.symm (j,k))
  funext i
  exact le_antisymm (le_of_not_gt (cannot hs hr eq.symm i)) (le_of_not_gt (cannot hr hs eq i))

def tag (a b i : I) : ℕ := (if i = a then 1 else 0) + (if i = b then 2 else 0)

private theorem distinct_tags : ∀ a b c d : I, (∀ i, tag a b i = tag c d i) → a = c ∧ b = d :=
  by decide

def radii (a b : I) (t : ℝ) (i : I) : ℝ := 1 + (tag a b i : ℝ)*t^2

def double (a b : I) (t : ℝ) := radial (radii a b t)

theorem double_injective {a b c d : I} {t : ℝ} (ht : t ≠ 0)
    (e : double a b t = double c d t) : a = c ∧ b = d := by
  have pos (x y i : I) : 0 < radii x y t i := by unfold radii; positivity
  have h := radial_injective (pos a b) (pos c d) e
  apply distinct_tags
  intro i
  have w : (tag a b i : ℝ)*t^2 = (tag c d i : ℝ)*t^2 :=
    add_left_cancel (show 1 + _ = 1 + _ from congrFun h i)
  exact Nat.cast_injective (mul_right_cancel₀ (pow_ne_zero 2 ht) w)

theorem double_move (a b : I) (t : ℝ) (g : Perm I) :
    relabel g.symm (double a b t) = double (g a) (g b) t := by
  funext ⟨i,j⟩
  by_cases ne : i = j
  · subst j
    simp [relabel, double, radial, table]
  change radial (radii a b t) (g.symm i,g.symm j) = radial (radii (g a) (g b) t) (i,j)
  rw [radial_pair _ _ _ (g.symm.injective.ne ne), radial_pair _ _ _ ne]
  simp only [radii, tag, g.symm_apply_eq]

variable {Y : Type} {m : Marking I} {read : Table I → Y}

theorem double_iff (h : Faithful m read) {t : ℝ} (ht : t ≠ 0) (a b c d : I) :
    read (double a b t) = read (double c d t) ↔ ∃ g, Allowed m g ∧ g a = c ∧ g b = d := by
  rw [h]
  constructor
  · rintro ⟨g, ag, e⟩
    exact ⟨g.symm, ag.symm, double_injective ht ((double_move a b t g.symm).symm.trans e)⟩
  rintro ⟨g, ag, rfl, rfl⟩
  exact ⟨g.symm, ag.symm, double_move a b t g⟩

/-- Only comparisons of outputs enter the permutation test. -/
def inferGroup (read : Table I → Y) (t : ℝ) : Set (Perm I) :=
  {g | ∀ a b, read (double a b t) = read (double (g a) (g b) t)}

theorem recover_double (h : Faithful m read) {t : ℝ} (ht : t ≠ 0) :
    inferGroup read t = (Recover.stabilizer m (table tetra) : Set (Perm I)) := by
  ext g
  constructor
  · intro tests
    have p (i j : I) := (double_iff h ht _ _ _ _).mp (tests i j)
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      obtain ⟨k,ak,e,_⟩ := p i i
      rw [← e]
      exact ak.1 i
    · intro i j
      obtain ⟨k,ak,e,d⟩ := p i j
      rw [← e, ← d]
      exact ak.2 i j
    · intro i j
      simp only [tetra_dist, g.injective.eq_iff]
  exact fun a i j => (double_iff h ht _ _ _ _).mpr ⟨g,a.1,rfl,rfl⟩

theorem physical_pair (h : Faithful m read) {t : ℝ} (ht : t ≠ 0) (a b c d : I) :
    read (double a b t) = read (double c d t) ↔
      joint m (table tetra) (ray a t) (ray b t) (ray c t) (ray d t) := by
  rw [double_iff h ht]
  constructor
  · rintro ⟨g, ag, rfl, rfl⟩
    exact ⟨g, ⟨ag,fun i j => by simp only [tetra_dist,g.injective.eq_iff]⟩,
      transport a t g.symm, transport b t g.symm⟩
  rintro ⟨g, ag, x, y⟩
  rw [transport] at x y
  exact ⟨g, ag.1, separate ht x, separate ht y⟩

theorem physical_nearby (h : Faithful m read) (U : Set (I → V)) (u : U ∈ 𝓝 tetra) :
    ∃ t : ℝ, t ≠ 0 ∧ (∀ a b, (fun i => radii a b t i • tetra i) ∈ U) ∧
      inferGroup read t = (Recover.stabilizer m (table tetra) : Set (Perm I)) := by
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, (fun i => radii a b t i • tetra i) ∈ U := by
    simp only [eventually_all]
    intro a b
    have ct : Continuous (fun t i => radii a b t i • tetra i) := by unfold radii; fun_prop
    exact ct.continuousAt (by simpa [radii] using u)
  obtain ⟨t, ht, pos⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  exact ⟨t, ne_of_gt pos, ht, recover_double h (ne_of_gt pos)⟩

/-- For these two candidates just two placements and one equality
test distinguish the groups at every nonzero amplitude. -/
theorem sensor_separates {t : ℝ} (ht : t ≠ 0) :
    sensor (mark true) (double 0 1 t) = sensor (mark true) (double 1 2 t) ∧
    sensor (mark false) (double 0 1 t) ≠ sensor (mark false) (double 1 2 t) := by
  have f (b : Bool) : Faithful (mark b) (sensor (mark b)) := sized_faithful (Probes.faithful _)
  rw [physical_pair (f true) ht, ne_eq, physical_pair (f false) ht]
  exact distinguishes ht

assert_kernel_only sensor_separates
assert_kernel_only radial_pair
assert_kernel_only radial_injective
assert_kernel_only double_injective
assert_kernel_only double_move
assert_kernel_only double_iff
assert_kernel_only recover_double
assert_kernel_only physical_pair
assert_kernel_only physical_nearby

end
end TetraStereo.Combinatorics.RingBoundary.Obstruction
