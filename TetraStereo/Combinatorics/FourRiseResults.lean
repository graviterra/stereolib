import TetraStereo.Combinatorics.FourRiseDistance

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

variable {n : ℕ} [NeZero n]

/-- The two labels have fixed minimum orbit distance four at every level.
    The first separating order is independent of that distance. -/
structure Level (s : ℕ) (w v : ZMod n → Bool) : Prop extends Threshold s w v where
  size₁ : (ones w).card = 2*(s-1)
  size₂ : (ones v).card = 2*(s-1)
  distance : errors w v = 4
  minimal : ∀ z ∈ views v, 4 ≤ errors w z

theorem six_counterexample : Level 8 Six.x Six.y :=
  ⟨Six.pair.2.2,Six.pair.1,Six.pair.2.1,Six.exampleChart.distance (by decide),
    fun _ => Six.exampleChart.min_distance (by decide)⟩

theorem every_even_order (s : ℕ) (e : Even s) (h : 4 ≤ s) (B : ℕ) :
    ∃ (N : ℕ) (_ : NeZero N), B < N ∧ ∃ x y : ZMod N → Bool, Level s x y := by
  obtain ⟨N,lt,⟨C⟩⟩ := arbitrarily_large (r := s-1) (by omega) (B + 4*s)
  letI : NeZero N := ⟨by omega⟩
  exact ⟨N,inferInstance,by omega,C.word false,C.word true,
    ⟨C.threshold e (by omega) (by omega),C.size _,C.size _,
      C.distance (by omega),fun _ => C.min_distance (by omega)⟩⟩

theorem Level.witness {s : ℕ} {w v : ZMod n → Bool}
    (t : Level s w v) (ev : Even s) (pos : 0 < s) :
    ∃ offsets : List (ZMod n), offsets.length + 1 = s ∧
      countBits (0::offsets) w ≠ countBits (0::offsets) v := by
  by_contra! same
  have eq : parityCounts s w = parityCounts s v := by
    funext x
    unfold parityCounts
    rw [← countBits_spec,← countBits_spec,same _ x.property]
  exact (lt_irrefl _) ((t.exactScans _ pos ev).mp eq)

/-- No decoding function, even with all invariant through-k scalar outputs,
    identifies the affine/color orbit uniformly across positive lengths. -/
theorem no_constant (k : ℕ) :
    ¬ (∀ (N : ℕ) [NeZero N] (x y : ZMod N → Bool), record k x = record k y → x ∈ views y) := by
  intro h
  obtain ⟨N,z,_,x,y,a,b⟩ := unbounded k 0
  exact b (h N x y a)

assert_kernel_only Mobile.blind
assert_kernel_only Mobile.records
assert_kernel_only arbitrarily_large
assert_kernel_only Chart.size
assert_kernel_only Chart.lower
assert_kernel_only Chart.pin
assert_kernel_only Chart.inconsistent
assert_kernel_only Chart.absent
assert_kernel_only Chart.present
assert_kernel_only Chart.missed
assert_kernel_only occurrence
assert_kernel_only Chart.separates
assert_kernel_only Chart.threshold
assert_kernel_only Chart.min_distance
assert_kernel_only Chart.distance
assert_kernel_only hierarchy
assert_kernel_only unbounded
assert_kernel_only Six.six_fails
assert_kernel_only six_counterexample
assert_kernel_only every_even_order
assert_kernel_only Level.witness
assert_kernel_only no_constant

#print axioms Six.six_fails
#print axioms six_counterexample
#print axioms every_even_order
#print axioms no_constant

end Rise

end
end TetraStereo.Four
