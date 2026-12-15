import TetraStereo.Combinatorics.UniversalDiamondSearch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Balanced letters on opposite sides of a seven-cycle

Model the two parities by two copies of the seven-cycle, with the odd
positions indexed opposite their even partners. A letter with m copies
on each side spans a complete bipartite graph on those two m-sets. The
allowed support has no such graph for m > 2. Its squares have the same
adjacent pair of indices on both sides. Only one singleton can remain,
so all opposite pairs agree.
-/

namespace TetraStereo.Combinatorics.Universal.Diamond

def Support (i j : Fin 7) : Prop := i = j ∨ i+1 = j ∨ j+1 = i
instance (i j : Fin 7) : Decidable (Support i j) := by unfold Support; infer_instance

set_option maxHeartbeats 1200000 in
private theorem square : ∀ i j k l : Fin 7, i ≠ j → k ≠ l →
    Support i k → Support i l → Support j k → Support j l → k = i ∨ k = j := by
  decide +kernel

theorem matched_pair {A B : Finset (Fin 7)} (same : A.card = B.card)
    (ok : ∀ i ∈ A, ∀ j ∈ B, Support i j) (big : 1 < A.card) :
    A.card = 2 ∧ A = B ∧ ∀ i ∈ A, ∀ j ∈ A, Support i j := by
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp big
  obtain ⟨k,hk,l,hl,ne'⟩ := Finset.one_lt_card.mp (same ▸ big : 1 < B.card)
  have sub : B ⊆ ({i,j} : Finset (Fin 7)) := by
    intro x hx
    obtain ⟨y,hy,ny⟩ : ∃ y ∈ B, x ≠ y := by
      by_cases e : x = k
      · exact ⟨l,hl,e ▸ ne'⟩
      exact ⟨k,hk,e⟩
    exact Finset.mem_insert.mpr ((square i j x y ne ny (ok i hi x hx)
      (ok i hi y hy) (ok j hj x hx) (ok j hj y hy)).imp_right Finset.mem_singleton.mpr)
  have into : ({i,j} : Finset (Fin 7)) ⊆ A := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hi
    exact hj
  have ab : B = A := Finset.eq_of_subset_of_card_le (sub.trans into) same.le
  have upper := Finset.card_le_card sub
  rw [Finset.card_pair ne] at upper
  exact ⟨by omega,ab.symm,by rwa [ab] at ok⟩

def fiber (E : Fin 7 → Fin 4) (x : Fin 4) := Finset.univ.filter fun i => E i = x

@[simp] theorem mem_fiber {E : Fin 7 → Fin 4} {x : Fin 4} {i : Fin 7} :
    i ∈ fiber E x ↔ E i = x := by simp [fiber]

theorem balance_forces_equality {E O : Fin 7 → Fin 4}
    (same : ∀ x, (fiber E x).card = (fiber O x).card)
    (ok : ∀ i j, E i = O j → Support i j) : E = O := by
  have pair (x) := matched_pair (same x) (fun i hi j hj =>
    ok i j ((mem_fiber.mp hi).trans (mem_fiber.mp hj).symm))
  have bound (x) : (fiber E x).card ≤ 2 := by
    by_cases h : 1 < (fiber E x).card
    · exact (pair x h).1.le
    omega
  have total : ∑ x, (fiber E x).card = 7 := by
    unfold fiber
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have rare (x y : Fin 4) (hx : (fiber E x).card ≤ 1) (hy : (fiber E y).card ≤ 1) :
      x = y := by
    have b₀ := bound 0
    have b₁ := bound 1
    have b₂ := bound 2
    have b₃ := bound 3
    rw [Fin.sum_univ_four] at total
    have cases' : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide +kernel
    rcases cases' x with rfl|rfl|rfl|rfl <;>
      rcases cases' y with rfl|rfl|rfl|rfl <;> first | rfl | omega
  funext i
  by_contra ne
  apply ne
  apply rare
  · by_contra! he
    have h : i ∈ fiber E (E i) := mem_fiber.mpr rfl
    rw [(pair _ he).2.1] at h
    exact ne (mem_fiber.mp h).symm
  by_contra! ho
  have h : i ∈ fiber O (O i) := mem_fiber.mpr rfl
  rw [← (pair _ ho).2.1] at h
  exact ne (mem_fiber.mp h)

assert_kernel_only matched_pair
assert_kernel_only balance_forces_equality

end TetraStereo.Combinatorics.Universal.Diamond
