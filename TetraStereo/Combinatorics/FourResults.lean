import TetraStereo.Combinatorics.FourDecoder

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

open Combinatorics.Universal.Recover Combinatorics.Universal.Recover.Intrinsic
open Combinatorics.Universal.Recover.Critical
variable {n : ℕ} [NeZero n]

/-- The fixed finitely computable decoder succeeds precisely when any decoder
    observing the entire damaged word could succeed on the same promises. -/
theorem complete {C : Finset ℕ} (valid : ∀ p ∈ C, 2 ≤ p ∧ p ∣ n) (e : ℕ) :
    (∀ p x (u : ZMod n → Bool), p ∈ C → Word p x → Close x u e →
      answer C e (fourBits u) = p) ↔
    Reads (· ∈ C) e (id : (ZMod n → Bool) → _) := by
  constructor
  · intro h
    exact ⟨fun x => answer C e (fourBits x),h⟩
  intro h
  have a := (universal_four valid e).1.mp ((universal_four valid e).2.mpr h)
  intro p x u hp hx hu
  exact reference_decoder a.1 a.2 hp hx hu

/-- Exact criterion for the integer-only observation. -/
theorem criterion {C : Finset ℕ} (valid : ∀ p ∈ C, 2 ≤ p ∧ p ∣ n) (e : ℕ) :
    (∀ p x (u : ZMod n → Bool), p ∈ C → Word p x → Close x u e →
      answer C e (fourBits u) = p) ↔
    (∀ p ∈ C, ∀ q ∈ C, p < q → p.Coprime q ∧ 2*e < n/(p*q)*(p+q-2)) := by
  rw [complete valid,(universal_four valid e).2.symm,(universal_four valid e).1]
  constructor
  · exact fun h p a q b c => ⟨h.1.independent p q a b c,h.2 p q a b c⟩
  intro h
  exact ⟨⟨valid,fun p q a b c => (h p a q b c).1⟩,fun p q a b c => (h p a q b c).2⟩

/-- Across this entire interval three-site access fails, while the same fixed
    fourth-order instrument succeeds. -/
theorem four_minimal (m : ℕ) [NeZero m] (e : ℕ) (lo : 204*m ≤ e) (hi : e < 210*m) :
    ¬ Reads label e (record (n := 210*(7*m)) 3) ∧
      Reads label e (fourBits (n := 210*(7*m))) :=
  ⟨(phase_transition m e lo hi).1,
    transfer (fun _ _ => fourBits_iff.mp) (phase_transition m e lo hi).2⟩

/-- On all lengths, any competing binary ring, without a sparsity promise on
    the competitor, must belong to the same orbit. -/
theorem four_reconstruct {w v : ZMod n → Bool}
    (size : (ones w).card ≤ 4 ∨ (ones (flip w)).card ≤ 4) :
    fourBits w = fourBits v ↔ ∃ (a : ZMod n) (d : (ZMod n)ˣ),
      w = step a d v ∨ w = flip (step a d v) := by
  rw [fourBits_iff,sparse_four size,has_view]

assert_kernel_only complete
assert_kernel_only criterion
assert_kernel_only four_minimal
assert_kernel_only four_reconstruct
assert_kernel_only singleton_answer
assert_kernel_only counter_exact
assert_kernel_only complete_record
assert_kernel_only channel_stable
assert_kernel_only scans_determine_tape
assert_kernel_only three_exact
assert_kernel_only all_information
assert_kernel_only local_population
assert_kernel_only view_population
assert_kernel_only beyond_history
assert_kernel_only channel
assert_kernel_only countBits_spec
assert_kernel_only equivalence
assert_kernel_only exact_four
assert_kernel_only expand
assert_kernel_only four_exact
assert_kernel_only isolate
assert_kernel_only layer_isolate
assert_kernel_only local_recovery
assert_kernel_only logarithmic
assert_kernel_only loss_eq
assert_kernel_only match_unique
assert_kernel_only minority
assert_kernel_only necessary_four
assert_kernel_only no_instrument
assert_kernel_only observe_order
assert_kernel_only one_arity
assert_kernel_only optimal
assert_kernel_only order_four
assert_kernel_only parity
assert_kernel_only parity_sharp
assert_kernel_only phase_transition
assert_kernel_only population
assert_kernel_only reconstruct
assert_kernel_only recover
assert_kernel_only reference_decoder
assert_kernel_only rename
assert_kernel_only same_order
assert_kernel_only scalar_iff
assert_kernel_only scan_stable
assert_kernel_only separation
assert_kernel_only sharp_period
assert_kernel_only sharp_scans
assert_kernel_only sieve
assert_kernel_only sparse_four
assert_kernel_only sparse_law
assert_kernel_only support_bound
assert_kernel_only tight_support
assert_kernel_only unit_pool
assert_kernel_only universal_four
assert_kernel_only whole_1470
assert_kernel_only whole_210
assert_kernel_only whole_word
assert_kernel_only wt_layer

#print axioms criterion
#print axioms four_minimal
#print axioms four_reconstruct
#print axioms whole_word

end
end TetraStereo.Four
