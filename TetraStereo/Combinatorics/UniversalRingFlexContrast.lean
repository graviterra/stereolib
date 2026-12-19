import TetraStereo.Combinatorics.UniversalRingFlexLabel

/-!
# A single pair of exact conformations tests every labelling

One can choose the two shapes before choosing the labels or the faithful
measurement. Only a partition into two adjacent pairs works. Every other
partition gives identical orbit sets on the entire equilateral family.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex.Four
open Universal.Choice.Orbit Equiv Obstruction HexagonStrip Filter Topology Set
noncomputable section

theorem probe_protocol {U : Set (I → V)} (hu : IsOpen U) (hp : tetra ∈ U) :
    ∃ p ∈ U, ∃ q ∈ U, Function.Injective p ∧ Function.Injective q ∧
      (∀ i, ‖p i - p (i+1)‖^2 = 8) ∧ (∀ i, ‖q i - q (i+1)‖^2 = 8) ∧
      table p ≠ table q ∧
      ∀ (s : I → ℕ) (Y Z : Type) (c : Table I → Y) (v : Table I → Z),
        Faithful (colour true s) c → Faithful (colour false s) v →
        (v (table p) = v (table q) ∧ c (table p) ≠ c (table q) ↔ Paired s) := by
  have inj : Function.Injective tetra := by
    intro i j e
    by_contra ne
    have h := tetra_dist i j
    rw [if_neg ne] at h
    change ‖tetra i - tetra j‖^2 = 8 at h
    norm_num [e] at h
  obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp
    (inter_mem (hu.mem_nhds hp) (show {p | Function.Injective p} ∈ 𝓝 tetra from keep_injective inj))
  obtain ⟨p,pw,q,qw,pe,qe,ne,flip⟩ := nearby_branches W op mem
  have h := equilateral_of_edges p 8 pe
  refine ⟨p,(sub pw).1,q,(sub qw).1,(sub pw).2,(sub qw).2,pe,qe,ne,?_⟩
  intro s Y Z c v fc fv
  rw [fv,ne_eq,fc]
  change (table q ∈ orbit (colour false s) (table p) ∧
    table q ∉ orbit (colour true s) (table p) ↔ Paired s)
  constructor
  · rintro ⟨hit,miss⟩
    by_contra fail
    rw [indistinguishable fail h] at miss
    exact miss hit
  intro yes
  exact (resolves_pair yes h ne (flip false)).symm

theorem one_label_fails : ¬ Paired ![1,0,0,0] := by unfold Paired; decide
theorem adjacent_works : Paired ![1,1,0,0] := by unfold Paired; decide
theorem opposite_fails : ¬ Paired ![1,0,1,0] := by unfold Paired; decide
theorem all_different_fails : ¬ Paired ![1,2,3,4] := by unfold Paired; decide

assert_kernel_only probe_protocol
assert_kernel_only one_label_fails
assert_kernel_only adjacent_works
assert_kernel_only opposite_fails
assert_kernel_only all_different_fails

end
end TetraStereo.Combinatorics.RingBoundary.Flex.Four
