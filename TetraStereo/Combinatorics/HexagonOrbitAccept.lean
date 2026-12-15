import TetraStereo.Combinatorics.HexagonOrbitAxes
import TetraStereo.Combinatorics.HexagonOrbitReject

/-!
# Every accepted word embeds, and only accepted words embed

The disjoint-edge verification is split into blocks of sixteen masks
to bound peak memory in the kernel. All inequalities use integer grids.
-/

namespace TetraStereo.Combinatorics.HexagonOrbit

open TetraStereo.Combinatorics.HexagonEnumeration

private def block (j : ℕ) : Prop :=
  ∀ i : Fin 16, valid (16*j+i.val) = true → Verify.checks (16*j+i.val)

private instance (j : ℕ) : Decidable (block j) := by
  unfold block
  infer_instance

set_option maxHeartbeats 18000000 in
private theorem block0 : block 0 := by decide +kernel

set_option maxHeartbeats 18000000 in
private theorem block1 : block 1 := by decide +kernel

set_option maxHeartbeats 18000000 in
private theorem block2 : block 2 := by decide +kernel

set_option maxHeartbeats 18000000 in
private theorem block3 : block 3 := by decide +kernel

set_option maxHeartbeats 18000000 in
private theorem block4 : block 4 := by decide +kernel

set_option maxHeartbeats 18000000 in
private theorem block5 : block 5 := by decide +kernel

set_option maxHeartbeats 18000000 in
private theorem block6 : block 6 := by decide +kernel

set_option maxHeartbeats 18000000 in
private theorem block7 : block 7 := by decide +kernel

private theorem all_checks (m : Fin 128) (h : valid m = true) : Verify.checks m := by
  have tot : ∀ j : Fin 8, block j := by
    intro j
    fin_cases j
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
  have e : m.val = 16*(m.val/16)+m.val%16 := by omega
  rw [e] at h ⊢
  exact tot ⟨m.val/16,by omega⟩ ⟨m.val%16,by omega⟩ h

theorem sample_fits (m : Fin 128) : (sample m).fits ↔ valid m = true := by
  constructor
  · intro he
    cases h : valid m with
    | false => exact (rejected m h he).elim
    | true => rfl
  · intro hm
    exact Verify.fit_of_checks m hm (all_checks m hm)

assert_kernel_only sample_fits

end TetraStereo.Combinatorics.HexagonOrbit
