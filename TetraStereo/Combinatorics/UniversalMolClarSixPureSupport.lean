import TetraStereo.Combinatorics.UniversalMolClarSixPurePlane

/-! # Every nonunique real target lies on one exceptional plane -/
namespace TetraStereo.Clar
open Finset Six Six.Pure Quantum Inertia Matching
open scoped Classical ComplexConjugate
noncomputable section

theorem Six.Pure.Balanced.proportional {H : Type*} {r : ℕ}
    {a : H → ℂ} {b : Fin r → H → ℂ} {p q : H}
    (h : Balanced a b) (n : gap a b p q = 0) (t : H) :
    a p * gap a b t q = a q * gap a b t p := by
  have k (i) : a p * conj (b i q) = a q * conj (b i p) := by
    simpa only [map_mul,h.real] using congrArg conj (h.factor n i)
  rw [gap,gap,mul_sub,mul_sub,mul_sum,mul_sum]
  congr 1
  · simp only [dot,h.real]
    ring
  apply sum_congr rfl
  intro i _
  rw [dot,dot,mul_add,mul_add,mul_left_comm (a p) (b i t),k,←mul_assoc (a p),
    h.factor n i]
  ring

namespace Patch50.Rigidity
variable {r : ℕ} {a : Coeff G.edge} {b : Fin r → Coeff G.edge}

theorem Consistent.same_branch (h : Consistent a b) : gap a b Q R = 0 := by
  by_contra n
  rcases h.only n with l|l
  · exact pq l.1.symm
  exact pr l.2.symm

theorem Consistent.neg (h : Consistent a b) (g : gap a b P R ≠ 0) : a R = -a Q := by
  have e := h.toBalanced.proportional h.same_branch P
  rw [eq_neg_of_add_eq_zero_left h.sum,mul_neg] at e
  apply mul_right_cancel₀ g
  rw [neg_mul,←e.symm,neg_neg]

theorem Consistent.active (h : Consistent a b) (g : gap a b P R ≠ 0) : a P ≠ 0 ∧ a Q ≠ 0 := by
  refine ⟨h.toBalanced.source g,fun e => h.toBalanced.target g ?_⟩
  rw [h.neg g,e,neg_zero]

theorem Consistent.inactive (h : Consistent a b) (g : gap a b P R ≠ 0)
    (t : Drawing50) (p : t ≠ P) (q : t ≠ Q) (n : t ≠ R) : a t = 0 := by
  by_contra s
  apply g
  have zero (u : Drawing50) : gap a b u t = 0 := by
    by_contra w
    rcases h.only w with ⟨_,e|e⟩|⟨_,e⟩
    · exact q e
    · exact n e
    exact p e
  exact h.toBalanced.trans s (zero _) (zero _)

theorem Consistent.plane (h : Consistent a b) (g : gap a b P R ≠ 0) :
    a = coordinate (a P) (a Q) := coordinate_eq _ (h.neg g) (h.inactive g)

theorem Consistent.layers (h : Consistent a b)
    (e : a = coordinate (a P) (a Q)) (i : Fin r) :
    b i = coordinate (b i P) (b i Q) := by
  apply coordinate_eq
  · have n : a R = -a Q := (congrFun e R).trans (negative _ _)
    by_cases u : a Q = 0
    · rw [h.toBalanced.inactive u,h.toBalanced.inactive (p := R) (by rw [n,u,neg_zero]),neg_zero]
    apply mul_left_cancel₀ u
    rw [h.toBalanced.factor h.same_branch i,n,neg_mul,mul_neg]
  intro t p q s
  exact h.toBalanced.inactive ((congrFun e t).trans (outside _ _ p q s)) i

assert_kernel_only Consistent.plane
assert_kernel_only Consistent.layers
end Patch50.Rigidity
end
end TetraStereo.Clar
