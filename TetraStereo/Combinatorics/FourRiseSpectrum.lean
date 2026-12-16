import TetraStereo.Combinatorics.FourRiseIsometry

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

/-- For a fixed desired threshold there is a whole progression of lengths. -/
theorem multiples (s : ℕ) (low : 4 ≤ s) (even : Even s) :
    ∃ b : ℕ, 0 < b ∧ ∀ (N : ℕ) [NeZero N], b ∣ N →
      ∃ w v : ZMod N → Bool, Level s w v := by
  obtain ⟨b,lt,⟨C⟩⟩ := arbitrarily_large (r := s-1) (by omega) (4*s)
  letI : NeZero b := ⟨by omega⟩
  refine ⟨b,by omega,?_⟩
  intro N pos h
  obtain ⟨m,e⟩ := h
  rw [mul_comm] at e
  subst N
  letI : NeZero m := ⟨fun z => pos.out (by rw [z,zero_mul])⟩
  have t := C.scaled_level (m := m) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
  rw [Nat.sub_add_cancel (by omega)] at t
  exact ⟨_,_,t⟩

/-- One common length supports the entire finite sequence of first
    separating orders. Every positive multiple of that length works too. -/
theorem spectrum (K : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ (N : ℕ) [NeZero N], b ∣ N →
      ∀ s : ℕ, 4 ≤ s → s ≤ K → Even s → ∃ w v : ZMod N → Bool, Level s w v := by
  induction K with
  | zero => exact ⟨1,by decide,fun _ _ _ _ a c => by omega⟩
  | succ K ih =>
    obtain ⟨b,pb,hb⟩ := ih
    by_cases a : 4 ≤ K+1 ∧ Even (K+1)
    · obtain ⟨c,pc,hc⟩ := multiples (K+1) a.1 a.2
      refine ⟨b*c,Nat.mul_pos pb pc,?_⟩
      intro N pos h s low hi even
      rcases hi.eq_or_lt with eq|lt
      · subst s
        exact hc N (dvd_trans (dvd_mul_left c b) h)
      exact hb N (dvd_trans (dvd_mul_right b c) h) s low (by omega) even
    refine ⟨b,pb,?_⟩
    intro N pos h s low hi even
    have ne : s ≠ K+1 := fun eq => a (eq ▸ And.intro low even)
    exact hb N h s low (by omega) even

/-- All even orders at least four occur, even at fixed orbit distance four. -/
theorem no_distance_bound (f : ℕ → ℕ) :
    ∃ (N : ℕ) (_ : NeZero N), ∃ x y : ZMod N → Bool,
      errors x y = 4 ∧ (∀ z ∈ views y, 4 ≤ errors x z) ∧ x ∉ views y ∧
      record (f (errors x y)) x = record (f (errors x y)) y := by
  obtain ⟨N,z,_,x,y,t⟩ := every_even_order (2*(f 4+2)) ⟨f 4+2,by omega⟩ (by omega) 0
  exact ⟨N,z,x,y,t.distance,t.minimal,t.distinct,(t.exactOrder _).mpr (by rw [t.distance];omega)⟩

assert_kernel_only Six.six_fails
assert_kernel_only six_counterexample
assert_kernel_only every_even_order
assert_kernel_only Level.witness
assert_kernel_only no_constant
assert_kernel_only Chart.scaled_threshold
assert_kernel_only Chart.scaled_level
assert_kernel_only multiples
assert_kernel_only spectrum
assert_kernel_only no_distance_bound
#print axioms spectrum
#print axioms no_distance_bound

end Rise

end
end TetraStereo.Four
