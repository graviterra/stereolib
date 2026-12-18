import TetraStereo.Combinatorics.UniversalMolClarSweep
import TetraStereo.Combinatorics.UniversalMolClarBudgetX

/-! # From independent tests to complete reconstruction -/
namespace TetraStereo.Clar.Packed
open Finset Columns MvPolynomial Stripe
open scoped Classical
noncomputable section
variable {I U V : Type*} [Fintype U] [Fintype V] {E : I → I → Prop}

def rowMap (L : U → V → ℂ) : (U → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun a v := ∑ i, a i * L i v
  map_add' a b := by funext v; simp [add_mul,sum_add_distrib]
  map_smul' k a := by funext v; simp [mul_assoc,mul_sum]

def Free (L : U → V → ℂ) :=
  ∀ a : U → ℂ, (∀ v, ∑ i, a i * L i v = 0) → ∀ i, a i = 0

variable {L : U → V → ℂ}

omit [Fintype V] in
theorem Free.inj (h : Free L) : Function.Injective (rowMap L) :=
  (injective_iff_map_eq_zero _).mpr (fun a k => funext (h a (congrFun k)))

theorem Free.card (h : Free L) : Fintype.card U ≤ Nat.card V := by
  have k := LinearMap.finrank_le_finrank_of_injective (f := rowMap L) h.inj
  rwa [Module.finrank_pi,Module.finrank_pi,← Nat.card_eq_fintype_card (α := V)] at k

theorem Free.full (h : Free L) (size : Nat.card V ≤ Fintype.card U) :
    Function.Surjective (rowMap L) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h.inj
  rw [Module.finrank_pi,Module.finrank_pi,←Nat.card_eq_fintype_card (α := V)]
  exact le_antisymm h.card size

theorem Free.solve (h : Free L) (size : Nat.card V ≤ Fintype.card U)
    (a : V → ℂ) (k : ∀ i, ∑ v, a v * L i v = 0) : ∀ v, a v = 0 := by
  intro v
  obtain ⟨b,eq⟩ := h.full size (Pi.single v 1)
  have r : ∑ i, b i * ∑ t, a t * L i t = 0 := by simp [k]
  simp only [mul_sum] at r
  rw [sum_comm] at r
  have key (t) : ∑ i, b i * (a t * L i t) = a t * (Pi.single v 1 : V → ℂ) t := by
    rw [←eq]
    change _ = a t * ∑ i, b i * L i t
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [key] at r
  rw [sum_eq_single_of_mem v (mem_univ _),Pi.single_eq_same,mul_one] at r
  · exact r
  intro t _ ne;rw [Pi.single_eq_of_ne ne,mul_zero]

omit [Fintype V] in
theorem row_free {n : ℕ} {r : Fin n → V → ℂ}
    (test : ∀ k, ∃ u v, r k u ≠ r k v ∧ ∀ j < k, r j u = r j v) : Free r := by
  intro a z
  by_contra! bad
  obtain ⟨i,ne⟩ := bad
  obtain ⟨k,h,max⟩ := (univ.filter fun j => a j ≠ 0).exists_max_image id
    ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  obtain ⟨u,v,g,p⟩ := test k
  have y : ∑ j, a j * (r j u - r j v) = 0 := by
    simp only [mul_sub,sum_sub_distrib,z,sub_self]
  rw [sum_eq_single_of_mem k (mem_univ _)] at y
  · exact mul_ne_zero (mem_filter.mp h).2 (sub_ne_zero.mpr g) y
  intro j _ jk
  by_cases n : a j = 0
  · rw [n,zero_mul]
  have l : j < k := lt_of_le_of_ne (max j (mem_filter.mpr ⟨mem_univ _,n⟩)) jk
  rw [p j l,sub_self,mul_zero]

assert_kernel_only Free.solve
end
end TetraStereo.Clar.Packed
