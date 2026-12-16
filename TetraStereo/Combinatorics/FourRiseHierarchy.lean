import TetraStereo.Combinatorics.FourRiseWitness

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

variable {r n s k : ℕ} [NeZero n]

/-- The least distinguishing order is the first even integer at least r. -/
structure Threshold (s : ℕ) (u v : ZMod n → Bool) : Prop where
  distinct : u ∉ views v
  exactOrder : ∀ k, record k u = record k v ↔ k < s
  exactScans : ∀ k, 0 < k → Even k → (parityCounts k u = parityCounts k v ↔ k < s)

namespace Chart
variable (C : Chart r n)

theorem threshold (e : Even s) (a : r ≤ s) (b : s ≤ r+1) :
    Threshold s (C.word false) (C.word true) := by
  have all (k : ℕ) : record k (C.word false) = record k (C.word true) ↔ k < s := by
    constructor
    · intro eq
      by_contra! ge
      exact C.separates e a (project_scans ge (complete_record.mp eq))
    intro lt
    by_cases t : k < r
    · exact C.lower t
    have u : k+1 = s := by omega
    have pos : 0 < k := by have := C.many;omega
    have even : Even (k-1) := by
      obtain ⟨j,hj⟩ := e
      exact ⟨j-1,by omega⟩
    have smaller := complete_record.mp (C.lower (show k-1 < r by omega))
    have z := (parity even).mpr smaller
    rw [Nat.sub_add_cancel pos] at z
    exact complete_record.mpr z
  refine ⟨fun h => C.separates e a (view_eq h _),all,?_⟩
  intro k hk ev
  rw [one_arity ev hk,← complete_record,all]

end Chart

/-- Arbitrarily long cyclic binary words realize each even separation
    threshold, with a number of marked positions independent of length. -/
theorem hierarchy (s : ℕ) (e : Even s) (h : 4 ≤ s) (B : ℕ) :
    ∃ (n : ℕ) (_ : NeZero n), B < n ∧
      ∃ u v : ZMod n → Bool, (ones u).card = 2*(s-1) ∧
        (ones v).card = 2*(s-1) ∧ Threshold s u v := by
  obtain ⟨n,lt,⟨C⟩⟩ := arbitrarily_large (r := s-1) (by omega) B
  letI : NeZero n := ⟨by omega⟩
  exact ⟨n,inferInstance,lt,C.word false,C.word true,C.size _,C.size _,
    C.threshold e (by omega) (by omega)⟩

theorem unbounded (k B : ℕ) :
    ∃ (n : ℕ) (_ : NeZero n), B < n ∧
      ∃ u v : ZMod n → Bool, record k u = record k v ∧ u ∉ views v := by
  obtain ⟨n,z,l,u,v,_,_,t⟩ := hierarchy (2*(k+2)) ⟨k+2,by omega⟩ (by omega) B
  exact ⟨n,z,l,u,v,(t.exactOrder _).mpr (by omega),t.distinct⟩

assert_kernel_only Chart.threshold
assert_kernel_only hierarchy
assert_kernel_only unbounded

end Rise

end
end TetraStereo.Four
