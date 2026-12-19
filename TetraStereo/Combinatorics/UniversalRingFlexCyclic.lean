import TetraStereo.Combinatorics.UniversalRingFlexConverse
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Int.GCD

/-!
# A single choice of representatives preserving every subgroup

For every finite cyclic group and every subgroup N, a section of the
cosets of N can simultaneously preserve all subgroups H. In particular
the choice does not depend on H. The pairwise construction uses Bézout,
and passage to an entire coset uses a minimal cyclic subgroup.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex
open Subgroup

variable {M : Type*} [Group M]

/-- Normalize the two exponents by their gcd. -/
theorem coprime_exponents [Finite M] (cyc : IsCyclic M) (x y : M) :
    ∃ a b : ℕ, a.Coprime b ∧ x ^ b = y ^ a := by
  letI := cyc
  obtain ⟨g,gen⟩ := IsCyclic.exists_monoid_generator (α := M)
  obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp (gen x)
  obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp (gen y)
  obtain ⟨a,b,cop,u,v⟩ := Nat.exists_coprime i j
  refine ⟨a,b,cop,?_⟩
  rw [← hi,← hj,← pow_mul,← pow_mul]
  apply congrArg (fun k : ℕ => g^k)
  exact (congrArg (· * b) u).trans ((Nat.mul_right_comm _ _ _).trans
    ((congrArg (· * Nat.gcd i j) (Nat.mul_comm a b)).trans
      ((Nat.mul_right_comm _ _ _).trans (congrArg (· * a) v.symm))))

/-- For a and b as above, take u+v=1 where u is a multiple of a and
v a multiple of b. Then x^v y^u is both a power of x and a power of y.
In the coset test the discrepancy is (x⁻¹ y)^u. -/
theorem cyclic_merge [Finite M] (cyc : IsCyclic M) (N : Subgroup M)
    (x y : M) (h : x⁻¹ * y ∈ N) :
    ∃ z ∈ zpowers x, z ∈ zpowers y ∧ x⁻¹ * z ∈ N := by
  letI := cyc
  letI := IsCyclic.commGroup (α := M)
  obtain ⟨a,b,cop,e⟩ := coprime_exponents cyc x y
  let u : ℤ := a * Nat.gcdA a b
  let v : ℤ := b * Nat.gcdB a b
  have bez : 1 = u + v := by
    simpa only [cop.gcd_eq_one,Nat.cast_one] using Nat.gcd_eq_gcd_ab a b
  have yu : y ^ u ∈ zpowers x := by
    unfold u
    rw [zpow_mul,zpow_natCast,← e]
    exact (zpowers x).zpow_mem (npow_mem_zpowers _ _) _
  have xv : x ^ v ∈ zpowers y := by
    unfold v
    rw [zpow_mul,zpow_natCast,e]
    exact (zpowers y).zpow_mem (npow_mem_zpowers _ _) _
  refine ⟨x ^ v * y ^ u,(zpowers x).mul_mem (zpow_mem_zpowers _ _) yu,
    (zpowers y).mul_mem xv (zpow_mem_zpowers _ _),?_⟩
  have cancel : x⁻¹ * x ^ v = (x⁻¹) ^ u := by
    calc
      _ = x ^ (-1 : ℤ) * x ^ v := by rw [zpow_neg_one]
      _ = x ^ (-1 + v) := (zpow_add x _ _).symm
      _ = x ^ (-u) := by rw [show -1 + v = -u by omega]
      _ = _ := by rw [zpow_neg,inv_zpow]
  rw [← mul_assoc,cancel,← mul_zpow]
  exact N.zpow_mem h _

/-- Each section is chosen before H. Cosets are left cosets, with
no normality assumption. -/
def UniversalSections (M : Type*) [Group M] : Prop :=
  ∀ N : Subgroup M, ∃ t : M → M,
    (∀ x, x⁻¹ * t x ∈ N) ∧
    (∀ x y, x⁻¹ * y ∈ N → t x = t y) ∧
    ∀ H : Subgroup M, ∀ x ∈ H, t x ∈ H

/-- It suffices to know how to merge two representatives. -/
theorem sections_of_merge [Finite M]
    (merge : CommonPower M) :
    UniversalSections M := by
  classical
  intro N
  let C (x : M) : Set M := {y | x⁻¹ * y ∈ N}
  have nonempty (x : M) : (C x).Nonempty :=
    ⟨x,show x⁻¹ * x ∈ N by rw [inv_mul_cancel]; exact N.one_mem⟩
  have rep (s : Set M) (ne : s.Nonempty) : ∃ z, MinimalFor (· ∈ s) zpowers z :=
    (Set.toFinite s).exists_minimalFor zpowers _ ne
  let choose (s : Set M) (ne : s.Nonempty) := Classical.choose (rep s ne)
  let t (x : M) := choose (C x) (nonempty x)
  have good (x : M) : MinimalFor (· ∈ C x) zpowers (t x) :=
    Classical.choose_spec (rep (C x) (nonempty x))
  refine ⟨t,fun x => (good x).1,?_,?_⟩
  · intro x y h
    have eq : C x = C y := by
      ext z
      change x⁻¹ * z ∈ N ↔ y⁻¹ * z ∈ N
      constructor
      · intro a
        simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
          N.mul_mem (N.inv_mem h) a
      intro b
      simpa only [mul_assoc,mul_inv_cancel_left] using N.mul_mem h b
    unfold t
    congr
    exact nonempty x
  intro H x hx
  obtain ⟨w,a,b,c⟩ := merge N x (t x) (good x).1
  have inc : zpowers (t x) ≤ zpowers w := (good x).2 c (zpowers_le.mpr b)
  exact (zpowers_le.mp (inc.trans ((zpowers_le.mpr a).trans (zpowers_le.mpr hx))))

theorem merge_of_sections (h : UniversalSections M) (N : Subgroup M)
    (x y : M) (xy : x⁻¹ * y ∈ N) :
    ∃ z ∈ zpowers x, z ∈ zpowers y ∧ x⁻¹ * z ∈ N := by
  obtain ⟨t,rep,constant,keeps⟩ := h N
  exact ⟨t x,keeps _ x (mem_zpowers _),by rw [constant x y xy]; exact keeps _ y (mem_zpowers _),
    rep x⟩

theorem commonPower_of_cyclic [Finite M] (cyc : IsCyclic M) : CommonPower M :=
  cyclic_merge cyc

theorem commonPower_iff_cyclic [Finite M] : CommonPower M ↔ IsCyclic M :=
  ⟨cyclic_of_commonPower,commonPower_of_cyclic⟩

/-- Universal simultaneous representatives characterize finite cyclic groups. -/
theorem sections_iff_cyclic [Finite M] : UniversalSections M ↔ IsCyclic M :=
  ⟨fun h => cyclic_of_commonPower (merge_of_sections h),
    fun h => sections_of_merge (commonPower_of_cyclic h)⟩

assert_kernel_only commonPower_of_cyclic
assert_kernel_only commonPower_iff_cyclic
assert_kernel_only sections_iff_cyclic
assert_kernel_only coprime_exponents
assert_kernel_only cyclic_merge
assert_kernel_only sections_of_merge
assert_kernel_only merge_of_sections

end TetraStereo.Combinatorics.RingBoundary.Flex
