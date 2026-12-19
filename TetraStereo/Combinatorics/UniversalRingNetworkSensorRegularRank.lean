import TetraStereo.Combinatorics.UniversalRingNetworkSensorRegular
import TetraStereo.Combinatorics.UniversalRingNetworkSensorDesign
import Mathlib.Data.ZMod.Basic

/-! # Sharp test order for a family of regular contact experiments

The elementary abelian group of order 2^r needs r generators. Every
subgroup of it can occur as a contact stabilizer under the same action
on the same framework by Regular.universal.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint.Regular
open Set
noncomputable section
open scoped Classical

/-- Adding an involution to a commuting family adds at most one coset. -/
theorem binary_bound {G : Type} [CommGroup G] [Finite G] (sq : ∀ x : G, x*x = 1)
    (S : Finset G) : Nat.card (Subgroup.closure (S : Set G)) ≤ 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    let K := Subgroup.closure (S : Set G)
    let L := Subgroup.closure ((insert a S : Finset G) : Set G)
    have pair (x : G) (hx : x ∈ L) : x ∈ K ∨ a*x ∈ K := by
      unfold L at hx
      induction hx using Subgroup.closure_induction with
      | mem x h =>
        rcases Finset.mem_insert.mp h with rfl | m
        · exact .inr (by rw [sq]; exact K.one_mem)
        exact .inl (Subgroup.subset_closure m)
      | one => exact .inl K.one_mem
      | inv x _ h => rwa [inv_eq_of_mul_eq_one_right (sq x)]
      | mul x y _ _ hx hy =>
        rcases hx with hx|hx <;> rcases hy with hy|hy
        · exact .inl (K.mul_mem hx hy)
        · exact .inr (by rw [mul_left_comm]; exact K.mul_mem hx hy)
        · exact .inr (by rw [← mul_assoc]; exact K.mul_mem hx hy)
        · have u := K.mul_mem hx hy
          rw [mul_mul_mul_comm,sq,one_mul] at u
          exact .inl u
    have sub : (L : Set G) ⊆ (K : Set G) ∪ (a * ·) '' (K : Set G) := by
      intro x hx
      rcases pair x hx with h|h
      · exact .inl h
      exact .inr ⟨a*x,h,by change a*(a*x) = x; rw [← mul_assoc,sq,one_mul]⟩
    rw [Finset.card_insert_of_notMem ha,pow_succ,mul_two]
    exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add ih ((ncard_image_le (Set.toFinite (K : Set G))).trans ih)))

abbrev Binary (r : ℕ) := Multiplicative (Fin r → ZMod 2)

theorem binary_order (r : ℕ) : Nat.card (Binary r) = 2 ^ r := by
  rw [Nat.card_eq_fintype_card,Fintype.card_congr
    (Multiplicative.toAdd : Binary r ≃ (Fin r → ZMod 2)),Fintype.card_fun,
    Fintype.card_fin,ZMod.card]

theorem binary_rank (r d : ℕ) : generatedWithin (Binary r) d ↔ r ≤ d := by
  constructor
  · intro h
    obtain ⟨S,b,e⟩ := h ⊤
    have sq (x : Binary r) : x*x = 1 := by
      apply Multiplicative.toAdd.injective
      ext i
      exact (show ∀ z : ZMod 2, z+z=0 by decide) (x.toAdd i)
    have le := binary_bound sq S
    rw [e,Subgroup.card_top,binary_order] at le
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le).trans b
  intro le H
  obtain ⟨S,b,e⟩ := log_cover (Binary r) H
  rw [binary_order,Nat.log_pow (by decide)] at b
  exact ⟨S,b.trans le,e⟩

theorem census_order (r d : ℕ) [Fintype (Subgroup (Binary r))] :
    (∀ f g : Subgroup (Binary r) → ℕ,
      (∀ U : Finset (Binary r), U.card ≤ d → census f U = census g U) → f = g) ↔
      r ≤ d :=
  (full_order d).trans (binary_rank r d)

assert_kernel_only binary_bound
assert_kernel_only binary_order
assert_kernel_only binary_rank
assert_kernel_only census_order
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint.Regular
