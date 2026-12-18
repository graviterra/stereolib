import TetraStereo.Combinatorics.UniversalMolClarTorCostGrow

/-! # The real and imaginary seeds for the parity law

When the price is strictly below three per patch, a diagonal
factor kills antipodal coherence. Exactly on this boundary
conjugation forces the additional cancellation at depth one.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Ranks
variable {h d : ℕ} {T U : Table (Fin h)}

theorem price_compare (w : Quantum.Word (Fin h)) : 3 * totalFlips w ≤ 2 * totalSpins w := by
  rw [totalFlips,totalSpins,mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  cases w j <;> decide

theorem hide (p : d ≤ 1) (a : ∀ w, totalFlips w < 2*h → T w = U w)
    (u : reflect T = (if Even (h+d) then T else U))
    (v : reflect U = (if Even (h+d) then U else T))
    (w) (l : below h d w) : T w = U w := by
  by_cases f : totalFlips w < 2*h
  · exact a w f
  have q := price_compare w
  unfold below at l
  have z := spin_parity w
  have m := congrFun u w
  have n := congrFun v w
  by_cases e : Even (h+d)
  · have odd : Odd (yset w).card := by
      apply Nat.not_even_iff_odd.mp
      intro j
      have k := z.mpr j
      rw [Nat.even_iff] at k e
      omega
    rw [if_pos e,reflect_odd _ _ odd] at m n
    linarith
  · have even : Even (yset w).card := by
      apply z.mp
      rw [Nat.even_iff] at e ⊢
      omega
    rw [if_neg e,reflect_even _ _ even] at m
    exact m

theorem pair_blind {w : Quantum.Word (Fin h)} (f : totalFlips w < 2*h) :
    Inertia.pair false w = Inertia.pair true w := by
  obtain ⟨j,p⟩ := gap_site f
  have z (b : Bool) : basis b (!b) w = 0 := by
    apply prod_eq_zero (mem_univ j)
    rcases p with e|e <;> cases b <;> simp [entry,e]
  simp [Inertia.pair,cat,catC,show basis false true w = 0 from z false,
    show basis true false w = 0 from z true]

theorem seed (hp : 1 ≤ h) (p : d ≤ 1) : Witness h d := by
  have size : 2^(d-1) = 1 := by rw [show d-1 = 0 by omega,pow_zero]
  by_cases e : Even (h+d)
  · refine ⟨table (vector (ghz 1)),table (vector (ghz (-1))),?_,?_,?_,?_,?_,?_⟩
    · rw [size]
      exact ensemble_rank _
    · rw [size]
      exact ensemble_rank _
    · exact mt tomography.mp ghz_diff
    · exact hide p (fun _ f => read_eq.mp (ghz_blind f)) (by simp [e,reflect_ghz])
        (by simp [e,reflect_ghz])
    · simp [e,reflect_ghz]
    · simp [e,reflect_ghz]
  cases h with
  | zero => omega
  | succ h =>
    refine ⟨Inertia.pair false,Inertia.pair true,?_,?_,pair_diff,?_,?_,?_⟩
    · rw [size]
      exact pair_rank _
    · rw [size]
      exact pair_rank _
    · exact hide p (fun _ f => pair_blind f) (by simp [e,reflect_pair]) (by simp [e,reflect_pair])
    · simp [e,reflect_pair]
    · simp [e,reflect_pair]

theorem construction (p : 1 ≤ h) (le : d ≤ h) : Witness h d := by
  induction d generalizing h with
  | zero => exact seed p (by omega)
  | succ d ih =>
    by_cases e : d = 0
    · exact seed p (by omega)
    cases h with
    | zero => omega
    | succ h => exact (ih (by omega) (by omega : d ≤ h)).grow (by omega)

assert_kernel_only hide
assert_kernel_only seed
assert_kernel_only construction
end
end TetraStereo.Clar.TorCost
