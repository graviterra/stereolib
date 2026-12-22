import TetraStereo.Gaussian.ColumnMinimumChains

/-!
# Graviterra — complementary limits for an old graph map

The two limiting labels are stable under the operator. Their ranks add
to the full rank. Their intersection is zero by testing successive
kernel levels against the limiting image. This constructs the splitting
used in the two-unit theorem, including the zero and full extremes.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat Set Topology Filter
variable {S : Hat.System} {I : Type} [Fintype I] {A : Arity S I}
  {t : (I → Space S) →+ (I → Space S)}

namespace Iteration
variable (H : Iteration A t)

def permanent : Cell A := ⨅ n, H.images n
def transient : Cell A := ⨆ n, H.kernels n

theorem permanent_stable : MapsTo t H.permanent.val H.permanent.val := by
  let x : Cell A := ⟨_,H.map.push H.permanent.old⟩
  have h : x ≤ H.permanent := by
    apply le_iInf
    intro n
    have u : x ≤ H.images (n+1) :=
      image_mono (show H.permanent ≤ H.images n from iInf_le _ n)
    exact u.trans (H.decreasing (Nat.le_succ n))
  exact fun _ hv => h (mem_image_of_mem t hv)

theorem transient_stable : MapsTo t H.transient.val H.transient.val := by
  let x : Cell A := ⟨_,H.map.pull H.transient.old⟩
  have h : H.transient ≤ x := by
    apply iSup_le
    exact fun n _ hv => (le_iSup H.kernels n) (H.stable n hv)
  exact fun _ hv => h hv

theorem images_limit : Tendsto (fun n => (H.images n).size) atTop (𝓝 H.permanent.size) :=
  Cell.continuous_size.down _ H.decreasing

theorem kernels_limit : Tendsto (fun n => (H.kernels n).size) atTop (𝓝 H.transient.size) :=
  Cell.continuous_size.up _ H.increasing

theorem total : H.transient.size + H.permanent.size = rank (univ : Set (I → Space S)) :=
  tendsto_nhds_unique_of_eventuallyEq (H.kernels_limit.add H.images_limit) tendsto_const_nhds
    (Eventually.of_forall H.finite)

theorem intersect (n : ℕ) : rank (H.permanent.val ∩ (H.kernels n).val) = 0 := by
  have a := (Cell.continuous_contact (H.kernels n).named).down H.images H.decreasing
  have b := H.images_limit.comp (tendsto_add_atTop_nat n)
  have e := tendsto_nhds_unique_of_eventuallyEq (a.add b) H.images_limit
    (Eventually.of_forall fun m => H.balance m n)
  exact add_right_cancel (e.trans (zero_add H.permanent.size).symm)

theorem disjoint : H.transient.val ∩ H.permanent.val = {0} := by
  apply trivial_of_rank (cap H.transient.named H.permanent.named)
  have a := (Cell.continuous_contact H.permanent.named).up H.kernels H.increasing
  exact tendsto_nhds_unique_of_eventuallyEq a tendsto_const_nhds
    (Eventually.of_forall fun n => by
      change rank ((H.kernels n).val ∩ H.permanent.val) = 0
      rw [inter_comm]
      exact H.intersect n)

theorem cover : join H.transient.val H.permanent.val = univ := by
  have a := modular H.transient.named H.permanent.named
  rw [H.disjoint,zero_rank,add_zero] at a
  by_contra e
  exact (strict (sum H.transient.named H.permanent.named) (A.named A.full)
    (subset_univ _) e).ne (a.trans H.total)

theorem no_fixed {v} (h : v ∈ H.transient.val) (e : t v = v) : v = 0 := by
  have a := (Cell.continuous_contact H.fixed).up H.kernels H.increasing
  have b : H.transient.val ∩ {x | t x = x} = {0} := by
    apply trivial_of_rank (cap H.transient.named H.fixed)
    exact tendsto_nhds_unique_of_eventuallyEq a tendsto_const_nhds
      (Eventually.of_forall fun n => by
        change rank ((H.kernels n).val ∩ {x | t x = x}) = 0
        rw [H.trivial,zero_rank])
  exact b.subset ⟨h,e⟩

theorem no_zero {v} (h : v ∈ H.permanent.val) (e : t v = 0) : v = 0 := by
  have k : v ∈ (H.kernels 1).val := e
  exact H.disjoint.subset ⟨(show H.kernels 1 ≤ H.transient from le_iSup _ 1) k,h⟩

theorem bijective_part :
    BijOn t H.permanent.val H.permanent.val := by
  have h : t '' H.permanent.val ⊆ H.permanent.val := image_subset_iff.mpr H.permanent_stable
  have z : {x ∈ H.permanent.val | t x = 0} = {0} :=
    Subset.antisymm (fun _ hx => H.no_zero hx.1 hx.2)
      (singleton_subset_iff.mpr ⟨zero H.permanent.named,t.map_zero⟩)
  have r := H.map.nullity H.permanent.named
  rw [z,zero_rank,add_zero] at r
  have eq : t '' H.permanent.val = H.permanent.val := by
    by_contra ne
    exact (strict (H.map.image H.permanent.named) H.permanent.named h ne).ne r.symm
  refine ⟨H.permanent_stable,?_,eq.symm.subset⟩
  intro x hx y hy e
  exact sub_eq_zero.mp (H.no_zero (sub H.permanent.named hx hy)
    ((map_sub t x y).trans (sub_eq_zero.mpr e)))

end Iteration
end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.Iteration.total
#print axioms Graviterra.ColumnMinimum.Iteration.disjoint
#print axioms Graviterra.ColumnMinimum.Iteration.cover
#print axioms Graviterra.ColumnMinimum.Iteration.no_fixed
#print axioms Graviterra.ColumnMinimum.Iteration.bijective_part
