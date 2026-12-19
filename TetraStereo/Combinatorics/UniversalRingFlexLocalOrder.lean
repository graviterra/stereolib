import TetraStereo.Combinatorics.UniversalRingFlexConverse
import Mathlib.Data.Int.GCD

/-!
# Finite and infinite order under the common-power test

Two finite-order elements lie in a finite cyclic subgroup. If one
element has infinite order, every finite-order element is trivial.
This dichotomy permits cancellation of nonzero integer exponents in
the latter case.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open Subgroup
variable {M : Type*} [Group M]

theorem CommonPower.inherit (h : CommonPower M) (S : Subgroup M) : CommonPower S := by
  apply commonPower_iff.mpr
  intro x y
  obtain ⟨z,zx,zy,zd⟩ := commonPower_iff.mp h (x : M) (y : M)
  have sub : z ∈ S := zpowers_le_of_mem x.property zx
  obtain ⟨a,e⟩ := mem_zpowers_iff.mp zx
  obtain ⟨b,f⟩ := mem_zpowers_iff.mp zy
  obtain ⟨c,d⟩ := mem_zpowers_iff.mp zd
  refine ⟨⟨z,sub⟩,mem_zpowers_iff.mpr ⟨a,?_⟩,mem_zpowers_iff.mpr ⟨b,?_⟩,
    mem_zpowers_iff.mpr ⟨c,?_⟩⟩
  · exact Subtype.ext (by rw [Subgroup.coe_zpow]; exact e)
  · exact Subtype.ext (by rw [Subgroup.coe_zpow]; exact f)
  · exact Subtype.ext (by rw [Subgroup.coe_zpow]; exact d)

theorem CommonPower.periodic_pair (h : CommonPower M) {x y : M}
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    ∃ g : M, x ∈ zpowers g ∧ y ∈ zpowers g := by
  letI : CommGroup M := { ‹Group M› with mul_comm := fun a b => (h.commute a b).eq }
  let S := zpowers x ⊔ zpowers y
  let f : (zpowers x) × (zpowers y) → S := fun t =>
    ⟨t.1.val * t.2.val,Subgroup.mul_mem_sup t.1.property t.2.property⟩
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨a,b,e⟩ := Subgroup.mem_sup'.mp z.property
    exact ⟨(a,b),Subtype.ext e⟩
  letI : Finite (zpowers x) := Finite.of_equiv _ (finEquivZPowers hx)
  letI : Finite (zpowers y) := Finite.of_equiv _ (finEquivZPowers hy)
  letI : Finite S := Finite.of_surjective f onto
  letI : IsCyclic S := cyclic_of_commonPower (h.inherit S)
  obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α := S)
  have all (z : S) : (z : M) ∈ zpowers (g : M) := by
    obtain ⟨k,eq⟩ := mem_zpowers_iff.mp (gen z)
    exact mem_zpowers_iff.mpr ⟨k,by rw [← Subgroup.coe_zpow,eq]⟩
  exact ⟨g,all ⟨x,Subgroup.mem_sup_left (mem_zpowers x)⟩,
    all ⟨y,Subgroup.mem_sup_right (mem_zpowers y)⟩⟩

private theorem fixed_power {a z : M} (ha : ¬ IsOfFinOrder a) (hz : z ∈ zpowers a)
    (ht : IsOfFinOrder (a⁻¹ * z)) : z = a := by
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hz
  by_cases e : k = 1
  · rw [e,zpow_one]
  obtain ⟨n,hn,en⟩ := isOfFinOrder_iff_zpow_eq_one.mp ht
  have same : a ^ (k-1) = a⁻¹ * a ^ k := by
    rw [zpow_sub,zpow_one,(Commute.zpow_self a k).inv_right.eq]
  exact False.elim (ha (isOfFinOrder_iff_zpow_eq_one.mpr
    ⟨(k-1)*n,mul_ne_zero (sub_ne_zero.mpr e) hn,by rw [zpow_mul,same,en]⟩))

theorem CommonPower.torsion_free (h : CommonPower M) {x : M} (hx : ¬ IsOfFinOrder x)
    {t : M} (ht : IsOfFinOrder t) : t = 1 := by
  have hy : ¬ IsOfFinOrder (x*t) := by
    intro hfin
    exact hx (by simpa using (h.commute _ _).isOfFinOrder_mul hfin ht.inv)
  obtain ⟨z,zx,zy,zd⟩ := commonPower_iff.mp h x (x*t)
  rw [inv_mul_cancel_left] at zd
  have xz : IsOfFinOrder (x⁻¹ * z) := ht.of_mem_zpowers zd
  have yz : IsOfFinOrder ((x*t)⁻¹ * z) := by
    rw [mul_inv_rev,mul_assoc]
    exact (h.commute _ _).isOfFinOrder_mul ht.inv xz
  have eq := (fixed_power hy zy yz).symm.trans (fixed_power hx zx xz)
  exact mul_left_cancel (eq.trans (mul_one x).symm)

theorem CommonPower.cancel_zpow (h : CommonPower M) {x : M} (hx : ¬ IsOfFinOrder x)
    {n : ℤ} (hn : n ≠ 0) {a b : M} (eq : a ^ n = b ^ n) : a = b := by
  apply mul_inv_eq_one.mp
  apply h.torsion_free hx
  exact isOfFinOrder_iff_zpow_eq_one.mpr ⟨n,hn,
    by rw [(h.commute a b⁻¹).mul_zpow,inv_zpow,eq,mul_inv_cancel]⟩

assert_kernel_only CommonPower.inherit
assert_kernel_only CommonPower.periodic_pair
assert_kernel_only CommonPower.torsion_free
assert_kernel_only CommonPower.cancel_zpow

end TetraStereo.Combinatorics.RingBoundary.Flex
