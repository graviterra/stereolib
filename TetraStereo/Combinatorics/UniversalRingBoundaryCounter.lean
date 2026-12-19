import TetraStereo.Combinatorics.UniversalFlipCutAffine
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TetraStereo.Combinatorics.UniversalFlipPlaneEmbedded
import TetraStereo.Combinatorics.UniversalFlipCutSegment
import TetraStereo.Combinatorics.UniversalFlipBridge
import TetraStereo.Combinatorics.UniversalFlipLiftRealize

/-!
# The ambient distance frontier of a four-cycle measures planarity

All six squared separations are reported, in the ambient space ℝ⁶.
At every attained reading in an open window, the frontier is exactly
zero oriented volume. In one such window every pose is an embedded
ring. A puckered square with a nonidentity symmetry has an interior
reading, while an asymmetric planar pose has a frontier reading.
On five or more sites, any set of reports containing every squared
pair distance has empty ambient interior.
-/
noncomputable section
namespace TetraStereo.Combinatorics.RingBoundary.Counter

open Universal.Flip UniversalStereo.Shape HexagonStrip Set
open scoped Topology
open Universal

/-- Entries 01,12,23,30,02,13 in order. -/
abbrev Report := Fin 6 → ℝ

def read (p : Pose) : Report :=
  ![lengths p 0 1, lengths p 1 2, lengths p 2 3, lengths p 3 0, lengths p 0 2, lengths p 1 3]

def table (x : Report) : Table :=
  ![![0,x 0,x 4,x 3], ![x 0,0,x 1,x 5], ![x 4,x 1,0,x 2], ![x 3,x 5,x 2,0]]

private theorem table_clean (x : Report) : Clean (table x) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

theorem table_read (p : Pose) : table (read p) = lengths p := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact ((lengths_clean p).2 _).symm | exact (lengths_clean p).1 _ _

private theorem table_cont : Continuous table := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [table] <;> fun_prop

private theorem pd_range {x : Report} (h : PD (table x)) : x ∈ range read := by
  have clean := table_clean x
  obtain ⟨p,hp⟩ := realize_of_psd _ clean.1 clean.2 ((psd_iff clean).mp h.psd)
  have eq : lengths p = table x := funext fun i => funext (hp i)
  refine ⟨p,?_⟩
  rw [read,eq]
  funext i
  fin_cases i <;> rfl

def square := FlipPlane.pucker 5 1

private theorem square_pd : PD (table (read square)) := by
  rw [table_read, lengths_pd]
  change FlipPlane.volume (FlipPlane.pucker 5 1) ≠ 0
  rw [FlipPlane.pucker_volume]
  norm_num

private theorem backward (x y : Report) (t : ℝ) (v : Fin 4 → ℝ) :
    form (table (x - t • y)) v = form (table x) v - t * form (table y) v := by
  have eq (i j : Fin 4) : table (x - t • y) i j = table x i j - t * table y i j := by
    fin_cases i <;> fin_cases j <;> simp [table]
  simp only [form, eq, mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.mul_sum]
  rw [neg_sub, sub_neg_eq_add, sub_eq_add_neg,add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Subtracting a small multiple of a full-rank report witnesses strict
positivity at any interior point of the realizable distance set. -/
theorem interior_iff (x : Report) :
    x ∈ interior (range read) ↔ PD (table x) := by
  constructor
  · intro hx
    let f : ℝ → Report := fun t => x - t • read square
    have ct : Continuous f := by unfold f; fun_prop
    have near : f ⁻¹' range read ∈ 𝓝 (0 : ℝ) := by
      apply ct.continuousAt.preimage_mem_nhds
      simpa [f, ← mem_interior_iff_mem_nhds] using hx
    obtain ⟨b,hb,sub⟩ := exists_Ico_subset_of_mem_nhds near (exists_gt _)
    obtain ⟨t,ht,htb⟩ := exists_between hb
    have mem : x - t • read square ∈ range read := sub ⟨ht.le,htb⟩
    obtain ⟨p,hp⟩ := mem
    intro v bal ne
    have ps := lengths_psd p v bal
    rw [← table_read p, hp, backward] at ps
    exact (mul_pos ht (square_pd v bal ne)).trans_le (sub_nonneg.mp ps)
  · exact fun h => interior_maximal
      (fun _ a => pd_range a) (pd_open.preimage table_cont) h

/-- This is the frontier in six-dimensional measurement space. -/
theorem frontier_iff {B : Set Report} (op : IsOpen B) {p : Pose} (hp : read p ∈ B) :
    read p ∈ frontier (B ∩ range read) ↔ orient p = 0 := by
  have mem : read p ∈ closure (B ∩ range read) := subset_closure ⟨hp,mem_range_self _⟩
  rw [frontier, mem_diff, interior_inter, op.interior_eq, mem_inter_iff,
    interior_iff, table_read, lengths_pd]
  simp only [mem, hp, true_and, ne_eq, not_not]

/-- One open window, invariant under the dihedral relabellings. -/
def window : Set Report :=
  {x | x 0 ∈ Ioo 80 123} ∩ {x | x 1 ∈ Ioo 80 123} ∩
  {x | x 2 ∈ Ioo 80 123} ∩ {x | x 3 ∈ Ioo 80 123} ∩
  {x | x 4 ∈ Ioo 123 250} ∩ {x | x 5 ∈ Ioo 123 250}

theorem window_open : IsOpen window := by
  have band (i : Fin 6) (a b : ℝ) : IsOpen {x : Report | x i ∈ Ioo a b} :=
    isOpen_Ioo.preimage (continuous_apply i)
  unfold window
  repeat' first | apply band | apply IsOpen.inter

/-- Every pose passing the window has disjoint opposite bonds and
consecutive supporting lines meeting only at the shared vertex. -/
theorem window_embedded {p : Pose} (hp : read p ∈ window) : FlipPlane.Embedded p := by
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := hp
  have h : FlipPlane.Fits 80 123 123 250 123 250 p :=
    ⟨Ioo_subset_Icc_self a, Ioo_subset_Icc_self b, Ioo_subset_Icc_self c,
      Ioo_subset_Icc_self d, Ioo_subset_Icc_self e, Ioo_subset_Icc_self f⟩
  exact h.embedded (by norm_num) (by norm_num)

def irregular : Pose :=
  ![!₂[0,0,0],!₂[10,0,0],!₂[10,9,0],!₂[1,11,0]]

theorem read_square : read square = ![104,104,104,104,200,200] := by
  simp only [read,lengths,FlipPlane.normXYZ]
  simp [square,FlipPlane.pucker]
  norm_num

theorem read_irregular : read irregular = ![100,81,85,122,181,202] := by
  simp only [read,lengths,FlipPlane.normXYZ]
  simp [irregular]
  norm_num

/-- `swap 1 3` is the reflection fixing the 02 diagonal. -/
theorem interior_symmetric :
    read square ∈ interior (window ∩ range read) ∧
    FlipPlane.Embedded square ∧
    (Equiv.swap (1 : Fin 4) 3 ≠ 1) ∧
    ∀ i j, lengths square (Equiv.swap 1 3 i) (Equiv.swap 1 3 j) = lengths square i j := by
  have h : read square ∈ window := by rw [read_square]; simp [window]; norm_num
  refine ⟨?_,window_embedded h,?_,?_⟩
  · rw [interior_inter,window_open.interior_eq]
    exact ⟨h,(interior_iff _).mpr square_pd⟩
  · intro he
    have bad := DFunLike.congr_fun he 1
    exact (by decide : (3 : Fin 4) ≠ 1) bad
  · rw [← table_read,read_square]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl

private theorem distinct_sums : Function.Injective (fun i => ∑ j, lengths irregular i j) := by
  rw [← table_read,read_irregular]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [table,Fin.sum_univ_succ] <;> norm_num

/-- No nonidentity permutation preserves this metric, even if one
disregards the graph and permits all 24 permutations. -/
theorem frontier_asymmetric :
    read irregular ∈ frontier (window ∩ range read) ∧
    FlipPlane.Embedded irregular ∧
    ∀ g : Equiv.Perm (Fin 4), (∀ i j, lengths irregular (g i) (g j) = lengths irregular i j) →
      g = 1 := by
  have h : read irregular ∈ window := by rw [read_irregular]; simp [window]; norm_num
  refine ⟨(frontier_iff window_open h).mpr ?_,window_embedded h,?_⟩
  · simp [orient,UniversalStereo.volumeAt,det,irregular]
  · intro g hp
    apply Equiv.ext
    intro i
    apply distinct_sums
    change ∑ j, lengths irregular (g i) j = ∑ j, lengths irregular i j
    rw [← Equiv.sum_comp g (lengths irregular (g i))]
    simp only [hp]

assert_kernel_only table_read
assert_kernel_only interior_iff
assert_kernel_only frontier_iff
assert_kernel_only window_open
assert_kernel_only window_embedded
assert_kernel_only read_square
assert_kernel_only read_irregular
assert_kernel_only interior_symmetric
assert_kernel_only frontier_asymmetric

section Clique
variable {I F X : Type} [Fintype I] [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Adding the same strictly positive number to every off-diagonal
squared distance forces affine independence, in any dimension. -/
theorem uniform_gap {p q : I → X} {t : ℝ} (ht : 0 < t)
    (eq : ∀ i j, i ≠ j → ‖q i - q j‖^2 = ‖p i - p j‖^2 - t) :
    AffineIndependent ℝ p := by
  classical
  rw [← pd_sq_dist_iff]
  intro v bal nz
  have row (i : I) : ∑ j, v i * v j * ‖q i-q j‖^2 =
      (∑ j, v i * v j * ‖p i-p j‖^2) + (v i)^2 * t := by
    calc
      _ = ∑ j, (v i * v j * ‖p i-p j‖^2 - v i*t*v j +
          if i = j then (v i)^2*t else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · subst j
          rw [if_pos rfl]
          simp
          ring
        · rw [if_neg hij, eq i j hij]
          ring
      _ = _ := by
        have zero : ∑ j, v i*t*v j = 0 := by rw [← Finset.mul_sum,bal,mul_zero]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, zero]
        simp
  have h := psd_sq_dist q v bal
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have pos : 0 < ∑ j, (v j)^2 * t :=
    Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg (v j)) ht.le)
      ⟨i, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hi) ht⟩
  simp only [form,row,Finset.sum_add_distrib] at h ⊢
  linarith

/-- Any protocol that reports all pair distances on a clique has
ambient interior only when that clique can be affinely independent.
The reports may contain arbitrarily many additional coordinates. -/
theorem clique_independent (select : I → I → F) (S : Set (F → ℝ))
    (realizes : ∀ y ∈ S, ∃ p : I → X, ∀ i j, i ≠ j → y (select i j) = ‖p i-p j‖^2)
    {x : F → ℝ} (hx : x ∈ interior S) (p : I → X)
    (hp : ∀ i j, i ≠ j → x (select i j) = ‖p i-p j‖^2) : AffineIndependent ℝ p := by
  let f : ℝ → F → ℝ := fun t k => x k - t
  have ct : Continuous f := by unfold f; fun_prop
  have near : f ⁻¹' S ∈ 𝓝 (0 : ℝ) := by
    apply ct.continuousAt.preimage_mem_nhds
    simpa [f, ← mem_interior_iff_mem_nhds] using hx
  obtain ⟨b,hb,sub⟩ := exists_Ico_subset_of_mem_nhds near (exists_gt _)
  obtain ⟨t,ht,htb⟩ := exists_between hb
  obtain ⟨q,hq⟩ := realizes (f t) (sub ⟨ht.le,htb⟩)
  apply uniform_gap (q := q) ht
  intro i j ne
  rw [← hq i j ne, ← hp i j ne]

/-- For a complete distance panel on any five or more sites in ℝ³,
**every** realized observation is on the ambient frontier. -/
theorem clique_frontier (select : I → I → F) (S : Set (F → ℝ))
    (realizes : ∀ y ∈ S, ∃ p : I → V, ∀ i j, i ≠ j → y (select i j) = ‖p i-p j‖^2)
    (large : 5 ≤ Fintype.card I) : S ⊆ frontier S := by
  intro x hx
  refine ⟨subset_closure hx, fun h => ?_⟩
  obtain ⟨p,hp⟩ := realizes x hx
  have b := (clique_independent select S realizes h p hp).card_le_finrank_succ
  have lim : Fintype.card I ≤ Module.finrank ℝ V + 1 :=
    b.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [show Module.finrank ℝ V = 3 from finrank_euclideanSpace_fin] at lim
  omega

assert_kernel_only uniform_gap
assert_kernel_only clique_independent
assert_kernel_only clique_frontier
end Clique

end TetraStereo.Combinatorics.RingBoundary.Counter

