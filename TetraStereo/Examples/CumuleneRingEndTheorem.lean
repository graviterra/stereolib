import TetraStereo.Examples.CumuleneRingExchange
import TetraStereo.Examples.CumuleneRingConstitutionalTransport
import TetraStereo.Examples.CumuleneRingRankedAddress

/-! The physical rank, mirror reading and public descriptor of the generated
ring at every order, for every sublist of the actual interior bonds. -/
namespace TetraStereo.Examples.CumuleneRingFamily
open OneCenter Engine RawMolecule
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private start from TetraStereo.Examples.CumuleneRingFamily
open private RingAlkeneAuxiliary.constitution? from TetraStereo.Engine.RingAlkeneAuxiliary
set_option autoImplicit false

/-- Exchanging the two ligand roots leaves every comparison-visible
constitutional field unchanged under the authoritative production compiler. -/
theorem ring_constitutional_tie (k : Nat) :
    RingAlkeneAuxiliary.constitution? (molecule k) 0 (start k 0) (start k 1) = some .eq := by
  obtain ⟨a,left⟩ := (RawTrees.arm_compilers_succeed k 0 (by decide)).1
  obtain ⟨b,right⟩ := (RawTrees.arm_compilers_succeed k 1 (by decide)).1
  have compiled (i : Nat) (key : CanonicalBranchKey) (read : RingMonoalkeneReport.key? (molecule k) 0 (start k i) = some key) :
      (molecule k).buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation
        ((molecule k).atomCount+1) (canonicalRoot 0 (start k i)) = some key := by
    unfold RingMonoalkeneReport.key? at read
    obtain ⟨v,hv,guarded⟩ := Option.bind_eq_some_iff.mp read
    cases ok : v.complete <;> simp [ok,guard] at guarded
    exact guarded ▸ hv
  have l := compiled _ _ left
  have r := compiled _ _ right
  rw [← RawTrees.exchange_root_arm k] at r
  have same := KeyExchange.tie_of_exchange (molecule k) representedRule1bObservation (RawTrees.exchangeNode k)
    (RawTrees.exchange_children k) (RawTrees.exchange_terminal k) (RawTrees.exchange_root k) _ _ _ _ l r
  simp [RingAlkeneAuxiliary.constitution?,left,right,same]

/-- The public end planner returns two physical orders. The first is even
exactly at full suppression, and the second has the opposite parity. -/
theorem ring_end_parity (k : Nat) (s : RingCoreCopies.Edges) (valid : s.Sublist (interior k)) :
    ∃ x y, ringEnd? k s = some (start k 0,start k 1,.hands x y) ∧
      ((molecule k).writtenNeighbors (sharedDonor k)).Perm x ∧
      ((molecule k).writtenNeighbors (sharedDonor k)).Perm y ∧
      permutationIsEven x = (s == interior k) ∧ permutationIsEven y = !(s == interior k) :=
  ring_end_parity_of_agreement k ((RawTrees.agreement_iff_constitution k).2 (ring_constitutional_tie k)) s valid

/-- The public cumulene reader succeeds at every order and mask on the
supplied family geometry, with the assigned descriptor fixed by full suppression. -/
theorem public_ring_descriptor (k : Nat) (s : RingCoreCopies.Edges) (valid : s.Sublist (interior k)) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s =
      some (expected k (s == interior k)) :=
  RawTrees.public_of_ring_tie k (ring_constitutional_tie k) s valid

theorem public_ring_winners (k : Nat) (s : RingCoreCopies.Edges) (valid : s.Sublist (interior k)) :
    ringWins? k s = some (s == interior k, !(s == interior k)) :=
  (expected_iff_ring_wins k s valid).mp (public_ring_descriptor k s valid)

/-- Two admissible suppression masks give different public descriptors exactly
when one of them suppresses the whole interior and the other does not. -/
theorem public_descriptors_differ_iff (k : Nat) (s t : RingCoreCopies.Edges)
    (hs : s.Sublist (interior k)) (ht : t.Sublist (interior k)) :
    RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) s ≠
      RingAlkeneAuxiliary.cumuleneInteriorChoice? (molecule k) (geometry k (molecule k)) 0 (far k) t ↔
      (s == interior k) ≠ (t == interior k) := by
  rw [public_ring_descriptor k s hs, public_ring_descriptor k t ht]
  cases s == interior k <;> cases t == interior k <;>
    by_cases odd : k % 2 == 1 <;> simp [expected, odd]

end TetraStereo.Examples.CumuleneRingFamily

assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.ring_constitutional_tie
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.ring_end_parity
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.public_ring_descriptor
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.public_ring_winners
assert_kernel_only TetraStereo.Examples.CumuleneRingFamily.public_descriptors_differ_iff
