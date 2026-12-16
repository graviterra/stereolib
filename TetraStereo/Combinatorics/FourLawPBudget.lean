import TetraStereo.Combinatorics.FourLawPExact

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

variable [Fact p.Prime] {k : ℕ}

theorem step_threshold (hp : 5 ≤ p) :
    Sufficient (Steps p) k ↔ stageOrder (p-1) ≤ k := by
  have size : Fintype.card (Steps p) = p-1 := by
    unfold Steps
    rw [Fintype.card_additive,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)]
  have ev : Even (Fintype.card (Steps p)) := by
    obtain ⟨r,hr⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact ⟨r,by omega⟩
  rw [cyclic_threshold (by omega) ev,size]

theorem registered_threshold (hp : 7 ≤ p) : TranslationBound p k ↔ 3 ≤ k := by
  constructor
  · intro h
    by_contra! bad
    apply inner_lower hp
    exact fun x y eq => h x y (fun L hl => eq L (hl.trans (by omega)))
  intro hk x y eq
  exact prime_inner p x y (fun L hl => eq L (hl.trans hk))

/-- The budget of composing two independent guarantees and rounding
to an even order. The second guarantee must work on every rational array. -/
def Independent (p k : ℕ) [NeZero p] : Prop :=
  Even k ∧ ∃ a b, TranslationBound p a ∧ Sufficient (Steps p) b ∧ a*b ≤ k

def primeCost (p : ℕ) := 2*((3*stageOrder (p-1)+1)/2)

theorem independent_iff (hp : 7 ≤ p) :
    Independent p k ↔ Even k ∧ primeCost p ≤ k := by
  unfold Independent primeCost
  constructor
  · rintro ⟨ev,a,b,ha,hb,hk⟩
    have le := (Nat.mul_le_mul ((registered_threshold hp).mp ha)
      ((step_threshold (by omega : 5 ≤ p)).mp hb)).trans hk
    exact ⟨ev,by obtain ⟨r,hr⟩ := ev;omega⟩
  rintro ⟨ev,hk⟩
  exact ⟨ev,3,stageOrder (p-1),prime_inner p,
    (step_threshold (by omega : 5 ≤ p)).mpr le_rfl,by omega⟩

/-- The optimal budget of this proof strategy is an upper bound on
the actual scanner. The converse would need binary realizability. -/
theorem prime_cost (hp : 7 ≤ p) : orderAt p ≤ primeCost p := by
  have f : StepBound p 3 (stageOrder (p-1)) := by
    intro x y eq
    exact (step_threshold (by omega : 5 ≤ p)).mpr le_rfl _ _ _
      (light_rat 3 y) (light_rat 3 x) eq
  refine odd_compose (prime_inner p) f ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    (even_two.mul_right _) ?_ ?_
  · unfold primeCost stageOrder
    split_ifs <;> decide
  unfold primeCost
  omega

theorem prime_scan (hp : 7 ≤ p) (x y : ZMod p → Bool) :
    parityCounts (primeCost p) x = parityCounts (primeCost p) y ↔ x ∈ views y :=
  (exact_parity (show Even (primeCost p) from even_two.mul_right _)
    (by unfold primeCost stageOrder;split_ifs <;> decide)).mp (prime_cost hp) x y

assert_kernel_only independent_iff
assert_kernel_only prime_cost
assert_kernel_only prime_scan

end Spectral

end Law

end
end TetraStereo.Four
