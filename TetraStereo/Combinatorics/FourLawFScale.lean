import TetraStereo.Combinatorics.FourLawFUpper

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

theorem at_least_two (n : ℕ) [NeZero n] (hn : 1 < n) : 2 ≤ orderAt n := by
  letI : Fact (1 < n) := ⟨hn⟩
  let x : ZMod n → Bool := fun i => decide (i = 0)
  let y : ZMod n → Bool := fun _ => false
  have eq : scans 0 x = scans 0 y := moment_law.mp (by simp [Tie,moment])
  have diff : x ∉ views y := by
    intro h
    obtain ⟨a,d,h|h⟩ := has_view.mp h
    · have e := congrFun h 0
      simp [x,step,y] at e
    have e := congrFun h 1
    simp [x,step,y,flip] at e
  have pos := lower eq diff
  obtain ⟨k,hk⟩ := even_order n
  omega

/-- The two-sided linear estimate stated after Theorem 6. The lower
bound uses twice the order so both inequalities stay in the naturals. -/
theorem linear_growth (n : ℕ) [NeZero n] (hn : 1 < n) :
    n.primeFactors.card ≤ 2 * orderAt n ∧ orderAt n ≤ 72 * n.primeFactors.card := by
  have hl := at_least_two n hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hp' : 0 < n.primeFactors.card :=
    card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne n⟩⟩
  obtain ⟨lo,hi⟩ := fourier_growth n
  omega

assert_kernel_only at_least_two
assert_kernel_only linear_growth
#print axioms linear_growth

end Law

end
end TetraStereo.Four
