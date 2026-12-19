import TetraStereo.Combinatorics.UniversalRingBoundaryMap
import TetraStereo.Combinatorics.UniversalRingBoundarySum

/-!
# A symmetry-free boundary criterion for finite measurements

For a continuous, open, closed map from a Hausdorff space with uniformly
finite fibers, a value lies on the frontier of locally constant fiber size
exactly when at least one input above it has no injective neighborhood.
Near each value the global count is the sum of positive local counts.
No action, dimension, metric, differentiability or path is assumed.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Measurement
open Set Filter Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (op : IsOpenMap f) (cl : IsClosedMap f) (fin : ∀ y, (fiber f y).Finite)
include op cl fin

theorem splitting (y : Y) (U : X → Set X)
    (around : ∀ x ∈ fiber f y, x ∈ U x ∧ IsOpen (U x))
    (dis : (fiber f y).PairwiseDisjoint U) :
    ∀ᶠ z in 𝓝 y,
      degree f z = ∑ x ∈ (fin y).toFinset, (U x ∩ fiber f z).ncard ∧
      (∀ x ∈ fiber f y, (U x ∩ fiber f z).Nonempty) ∧
      (degree f z = degree f y ↔ ∀ x ∈ fiber f y, (U x ∩ fiber f z).Subsingleton) := by
  filter_upwards [localized op cl y (fin y) U around] with z hz
  exact ⟨sum_pieces (fin y) (fin z) U dis hz.1,hz.2,
    sum_eq_iff (fin y) (fin z) U dis hz.1 hz.2⟩

variable [T2Space X]

theorem lower (y : Y) : ∀ᶠ z in 𝓝 y, degree f y ≤ degree f z := by
  obtain ⟨U,a,d⟩ := (fin y).t2_separation
  filter_upwards [splitting op cl fin y U (fun x _ => a x) d] with z hz
  rw [hz.1]
  calc
    degree f y = ∑ _x ∈ (fin y).toFinset, 1 := by
      simp [degree]
      exact Set.ncard_eq_toFinset_card _ (fin y)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      exact (Set.ncard_pos ((fin z).subset Set.inter_subset_right)).mpr
        (hz.2.1 x ((fin y).mem_toFinset.mp hx))

theorem constant_dense (bound : ∃ n, ∀ y, degree f y ≤ n) : Dense (constantPart f) := by
  obtain ⟨n,b⟩ := bound
  intro y
  rw [mem_closure_iff]
  intro U u uy
  have bdd : BddAbove (degree f '' U) := ⟨n, by rintro _ ⟨z,_,rfl⟩; exact b z⟩
  obtain ⟨z,uz,great⟩ := Nat.sSup_mem ((show U.Nonempty from ⟨y,uy⟩).image (degree f)) bdd
  refine ⟨z,uz,?_⟩
  change ∀ᶠ w in 𝓝 z, degree f w = degree f z
  filter_upwards [u.mem_nhds uz,lower op cl fin z] with w uw le
  exact le_antisymm ((le_csSup bdd (mem_image_of_mem _ uw)).trans_eq great.symm) le

theorem constant_iff (ct : Continuous f) (y : Y) :
    y ∈ constantPart f ↔ ∀ x ∈ fiber f y, ¬ Branch f x := by
  obtain ⟨U,a,d⟩ := (fin y).t2_separation
  constructor
  · intro fixed x hx branch
    have quiet : ∀ᶠ z in 𝓝 y, degree f z = degree f y := fixed
    have few : ∀ᶠ z in 𝓝 y, (U x ∩ fiber f z).Subsingleton :=
      ((splitting op cl fin y U (fun p _ => a p) d).and quiet).mono
        fun _ e => e.1.2.2.mp e.2 x hx
    rw [← (show f x = y from hx)] at few
    have near : ∀ᶠ p in 𝓝 x, (U x ∩ fiber f (f p)).Subsingleton :=
      (ct.continuousAt (x := x)).eventually few
    exact branch _ (inter_mem ((a x).2.mem_nhds (a x).1) near)
      fun _ p _ q e => p.2 ⟨p.1,rfl⟩ ⟨q.1,e.symm⟩
  intro ok
  have existsV (x : X) : ∃ V : Set X, (x ∈ V ∧ IsOpen V) ∧ V ⊆ U x ∧
      (x ∈ fiber f y → Set.InjOn f V) := by
    by_cases hx : x ∈ fiber f y
    · have nb := ok x hx
      simp only [Branch,not_forall,not_not] at nb
      obtain ⟨B,b,inj⟩ := nb
      exact ⟨U x ∩ interior B,⟨⟨(a x).1,mem_interior_iff_mem_nhds.mpr b⟩,
        (a x).2.inter isOpen_interior⟩,inter_subset_left,
        fun _ => inj.mono (Set.inter_subset_right.trans interior_subset)⟩
    exact ⟨U x,a x,Subset.rfl,fun e => (hx e).elim⟩
  choose V p using existsV
  have sep : (fiber f y).PairwiseDisjoint V := by
    intro x hx z hz ne
    exact (d hx hz ne).mono (p x).2.1 (p z).2.1
  change ∀ᶠ z in 𝓝 y, degree f z = degree f y
  filter_upwards [splitting op cl fin y V (fun x _ => (p x).1) sep] with z hz
  apply hz.2.2.mpr
  intro x hx s hs t ht
  exact (p x).2.2 hx hs.1 ht.1 ((show f s = z from hs.2).trans (Eq.symm ht.2))

theorem frontier_iff (ct : Continuous f) (bound : ∃ n, ∀ y, degree f y ≤ n) (y : Y) :
    y ∈ frontier (constantPart f) ↔ ∃ x, f x = y ∧ Branch f x := by
  rw [frontier,(constant_open f).interior_eq,(constant_dense op cl fin bound).closure_eq,
    Set.mem_diff,and_iff_right (mem_univ _),constant_iff op cl fin ct]
  simp [fiber]

assert_kernel_only splitting
assert_kernel_only lower
assert_kernel_only constant_dense
assert_kernel_only constant_iff
assert_kernel_only frontier_iff

end
end TetraStereo.Combinatorics.RingBoundary.Measurement
