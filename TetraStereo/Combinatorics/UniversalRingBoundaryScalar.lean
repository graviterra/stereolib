import TetraStereo.Combinatorics.UniversalRingBoundaryBondDensity
import Mathlib.Topology.Order.IntermediateValue

/-!
# A one-dimensional ambient boundary that detects a preserved permutation

For each candidate add the squared changes of measured squared lengths.
Multiplying these losses tests whether at least one candidate survives.
Scaling a pose by t multiplies the report by t^(4|A|). A positive
report is interior whenever small two-sided changes of overall scale
are allowed at the pose. Zero is an endpoint because losses are nonnegative.

Choose nonidentity graph automorphisms for a bond symmetry test and
all pair distances for the full metric test. An arbitrary bond selection
may admit length coincidences that do not preserve any spatial isometry.
-/

namespace TetraStereo.Combinatorics.RingBoundary
open HexagonStrip Set Filter Topology
noncomputable section

/-- A local dilation through the pose suffices. The set U can have empty
interior in the full coordinate space, as with scale-free angle constraints. -/
theorem homogeneous_boundary {X : Type*} [MulAction ℝ X] (f : X → ℝ)
    (nonneg : ∀ x, 0 ≤ f x) {d : ℕ} (hd : d ≠ 0)
    (scale : ∀ x (t : ℝ), 0 ≤ t → f (t • x) = t^d * f x)
    {U : Set X} {x : X} (radial : {t : ℝ | t • x ∈ U} ∈ 𝓝 1) :
    f x ∈ frontier (f '' U) ↔ f x = 0 := by
  have hx : x ∈ U := by simpa using (mem_of_mem_nhds radial)
  constructor
  · intro bound
    by_contra ne
    have pos := lt_of_le_of_ne (nonneg x) (Ne.symm ne)
    obtain ⟨a,b,mid,nh,sub⟩ := exists_Icc_mem_subset_of_mem_nhds
      (inter_mem (Ioi_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)) radial)
    have ab := mid.1.trans mid.2
    have ha : 0 < a := (sub (left_mem_Icc.mpr ab)).1
    have strict := Icc_mem_nhds_iff.mp nh
    let F := fun t : ℝ => t^d * f x
    have lo : F a < f x := mul_lt_of_lt_one_left pos (pow_lt_one₀ ha.le strict.1 hd)
    have hi : f x < F b := lt_mul_of_one_lt_left pos (one_lt_pow₀ strict.2 hd)
    apply bound.2
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (Icc_mem_nhds lo hi) ?_
    intro y hy
    have cont : Continuous F := by unfold F; fun_prop
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc ab cont.continuousOn hy
    exact ⟨t • x,(sub ht).2,scale x t (sub ht).1.le⟩
  · intro eq
    have sub : f '' U ⊆ Ici 0 := by
      rintro _ ⟨y,_,rfl⟩
      exact nonneg y
    refine ⟨subset_closure ⟨x,hx,rfl⟩,fun h => ?_⟩
    have bad := interior_mono sub h
    rw [interior_Ici,eq] at bad
    exact lt_irrefl (0 : ℝ) bad

variable {I : Type} [Fintype I] (edge : I → I → Prop) (A : Finset (Equiv.Perm I))

private def pairs : Finset (I × I) := by
  classical
  exact Finset.univ.filter (fun ij => edge ij.1 ij.2)

private def loss (p : I → V) (g : Equiv.Perm I) (ij : I × I) :=
  (‖p (g ij.1) - p (g ij.2)‖^2 - ‖p ij.1 - p ij.2‖^2)^2

/-- An explicit report using products, sums and squared lengths only. -/
def bondGap (p : I → V) : ℝ := ∏ g ∈ A, ∑ ij ∈ pairs edge, loss p g ij

theorem bondGap_nonneg (p : I → V) : 0 ≤ bondGap edge A p :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem bondGap_eq_zero (p : I → V) :
    bondGap edge A p = 0 ↔ ∃ g ∈ A, ∀ i j, edge i j →
      ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2 := by
  classical
  rw [bondGap, Finset.prod_eq_zero_iff]
  apply exists_congr
  intro g
  have h (ij : I × I) (_ : ij ∈ pairs edge) : 0 ≤ loss p g ij := sq_nonneg _
  rw [Finset.sum_eq_zero_iff_of_nonneg h]
  simp [pairs, loss, Prod.forall, sub_eq_zero]

theorem bondGap_continuous : Continuous (bondGap edge A) := by
  unfold bondGap loss
  fun_prop

theorem bondGap_scale (p : I → V) (t : ℝ) (ht : 0 ≤ t) :
    bondGap edge A (t • p) = t^(4*A.card) * bondGap edge A p := by
  have rescale (g : Equiv.Perm I) (ij : I × I) :
      loss (t • p) g ij = t^4 * loss p g ij := by
    simp only [loss, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    ring
  simp only [bondGap, rescale, ← Finset.mul_sum, Finset.prod_mul_distrib,
    Finset.prod_const, pow_mul]

theorem bondGap_boundary (ha : A.Nonempty) {U : Set (I → V)} {p : I → V}
    (radial : {t : ℝ | t • p ∈ U} ∈ 𝓝 1) :
    bondGap edge A p ∈ frontier (bondGap edge A '' U) ↔ bondGap edge A p = 0 :=
  homogeneous_boundary _ (bondGap_nonneg edge A)
    (mul_ne_zero (by decide : (4 : ℕ) ≠ 0) (Finset.card_pos.mpr ha).ne')
    (bondGap_scale edge A) radial

theorem bondGap_frontier_iff (ha : A.Nonempty) {U : Set (I → V)} (hu : IsOpen U)
    {p : I → V} (hp : p ∈ U) :
    bondGap edge A p ∈ frontier (bondGap edge A '' U) ↔
      ∃ g ∈ A, ∀ i j, edge i j → ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2 := by
  have ct : Continuous (fun t : ℝ => t • p) := by fun_prop
  have rad : {t : ℝ | t • p ∈ U} ∈ 𝓝 1 :=
    (hu.preimage ct).mem_nhds (by simpa using hp)
  exact (bondGap_boundary edge A ha rad).trans (bondGap_eq_zero edge A p)

assert_kernel_only homogeneous_boundary
assert_kernel_only bondGap_nonneg
assert_kernel_only bondGap_eq_zero
assert_kernel_only bondGap_continuous
assert_kernel_only bondGap_scale
assert_kernel_only bondGap_boundary
assert_kernel_only bondGap_frontier_iff

end
end TetraStereo.Combinatorics.RingBoundary
