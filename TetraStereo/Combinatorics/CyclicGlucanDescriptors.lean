import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.SetTheory.Cardinal.Finite
import TetraStereo.KernelOnly

/-! # Recovery of residue configurations from locanted descriptors

The four-state model assumes that the five priority frames are known for the
specified constitution and numbering. Its reference vector is the absolute
descriptor vector for an α-D residue in those frames. Any known per-carbon
inversion is therefore included in the reference.
-/

namespace TetraStereo.Combinatorics.CyclicGlucanDescriptors

variable {I A B : Type*}

/-- Locant-specific bijections give an inverse on full registered vectors. -/
def registeredEquiv (frame : I → A ≃ B) : (I → A) ≃ (I → B) where
  toFun w i := frame i (w i)
  invFun v i := (frame i).symm (v i)
  left_inv _ := funext fun i => (frame i).symm_apply_apply _
  right_inv _ := funext fun i => (frame i).apply_symm_apply _

/-- A fixed cyclic shift registers the two full descriptor arrays exactly when
it registers the residue arrays, provided the local readers transport with it.
Local readers may have a proper subset of valid outputs. -/
theorem cyclic_descriptor_shift_iff {n : ℕ} (left right : Fin n → A → B)
    (injective : ∀ i, Function.Injective (right i)) (shift : Fin n)
    (frames : ∀ i, right i = left (finCycle shift i)) (u v : Fin n → A) :
    (∀ i, right i (v i) = left (finCycle shift i) (u (finCycle shift i))) ↔
      v = u ∘ finCycle shift := by
  constructor
  · intro same
    funext i
    apply injective i
    simpa only [frames i, Function.comp_apply] using same i
  · rintro rfl i
    simp [frames i]

/-- The first bit means L (false for D); the second means β (false for α). -/
abbrev Residue := Bool × Bool

/-- Indices 0 through 4 denote C1 through C5 in sugar numbering. -/
abbrev Row := Fin 5 → Bool

/-- Inverting the series changes all five hands, and changing the anomer
changes only C1. Both operations are measured from the specified α-D reference. -/
def describe (reference : Row) (s : Residue) (c : Fin 5) : Bool :=
  reference c ^^ (if c = 0 then s.1 ^^ s.2 else s.1)

/-- Cancel the local reference in the C1 and nonanomeric readings to recover
the series and the anomer, in that order. -/
def decodePair (reference : Row) (c : Fin 5) (row : Row) : Residue :=
  let isL := reference c ^^ row c
  (isL, isL ^^ (reference 0 ^^ row 0))

theorem decodePair_describe (reference : Row) {c : Fin 5} (hc : c ≠ 0) (s : Residue) :
    decodePair reference c (describe reference s) = s := by
  simp [decodePair, describe, hc]

/-- A proposed five-locant row is realizable exactly when C2 through C5 give
the same series after canceling their respective reference letters. -/
theorem realizable_row_iff (reference row : Row) :
    row ∈ Set.range (describe reference) ↔
      ∀ c : Fin 5, c ≠ 0 → (reference c ^^ row c) = (reference 1 ^^ row 1) := by
  constructor
  · rintro ⟨s, rfl⟩ c hc
    simp [describe, hc]
  · intro consistent
    refine ⟨decodePair reference 1 row, ?_⟩
    funext c
    by_cases zero : c = 0
    · subst c
      simp only [describe, decodePair]
      cases reference 0 <;> cases row 0 <;> cases reference 1 <;> cases row 1 <;> rfl
    · have same := congrArg (Bool.xor (reference c)) (consistent c zero).symm
      simpa [describe, decodePair, zero] using same

/-- The exact distance counts four series bits and one series-anomer parity bit. -/
theorem descriptor_distance (reference : Row) (s t : Residue) :
    (Finset.univ.filter (fun c => describe reference s c ≠ describe reference t c)).card =
      (if s.1 = t.1 then 0 else 4) + (if (s.1 ^^ s.2) = (t.1 ^^ t.2) then 0 else 1) := by
  simp only [describe, ne_eq, Bool.xor_right_inj]
  revert s t
  decide

/-- A set of locants distinguishes all four states exactly when it contains C1
and at least one of C2 through C5. -/
theorem locants_identify_iff (reference : Row) (locants : Set (Fin 5)) :
    (∀ s t : Residue, (∀ c ∈ locants, describe reference s c = describe reference t c) → s = t) ↔
      0 ∈ locants ∧ ∃ c ∈ locants, c ≠ 0 := by
  constructor
  · intro identifies
    constructor
    · by_contra missing
      have clash := identifies (false, false) (false, true) (by
        intro c hc
        have nz : c ≠ 0 := fun h => missing (h ▸ hc)
        simp [describe, nz])
      contradiction
    · by_contra missing
      have clash := identifies (false, false) (true, true) (by
        intro c hc
        have zero : c = 0 := by by_contra nz; exact missing ⟨c, hc, nz⟩
        simp [describe, zero])
      contradiction
  · rintro ⟨h0, c, hc, nz⟩ s t same
    calc
      s = decodePair reference c (describe reference s) := (decodePair_describe _ nz _).symm
      _ = decodePair reference c (describe reference t) := by
        simp only [decodePair, same c hc, same 0 h0]
      _ = t := decodePair_describe _ nz _

/-- A fixed panel identifies every indexed word precisely when it includes
C1 and at least one nonanomeric carbon on each residue independently. -/
theorem registered_locants_iff (reference : I → Row) (locants : I → Set (Fin 5)) :
    (∀ u v : I → Residue, (∀ i c, c ∈ locants i →
      describe (reference i) (u i) c = describe (reference i) (v i) c) → u = v) ↔
    ∀ i, 0 ∈ locants i ∧ ∃ c ∈ locants i, c ≠ 0 := by
  classical
  constructor
  · intro identifies i
    apply (locants_identify_iff (reference i) (locants i)).mp
    intro s t same
    let atSite (state : Residue) (j : I) := if j = i then state else (false, false)
    have equal := identifies (atSite s) (atSite t) (by
      intro j c hc
      by_cases here : j = i
      · subst j
        simpa only [atSite, if_pos rfl] using same c hc
      · simp [atSite, here])
    simpa only [atSite, if_pos rfl] using congrFun equal i
  · intro panels u v same
    exact funext fun i => (locants_identify_iff _ _).mpr (panels i) (u i) (v i) (same i)

/-- All n local inverses apply independently on a locanted ring with known frames. -/
theorem registered_rows_injective {n : ℕ} (reference : Fin n → Row) :
    Function.Injective (fun w : Fin n → Residue => fun i => describe (reference i) (w i)) := by
  intro u v same
  funext i
  have rows := congrFun same i
  have decoded := congrArg (decodePair (reference i) 1) rows
  simpa only [decodePair_describe _ (by decide : (1 : Fin 5) ≠ 0)] using decoded

/-- The exact number of distinct registered five-letter-per-residue vectors.
This counts indexed starts before quotienting by cyclic rotations. -/
theorem registered_row_count (n : ℕ) (reference : Fin n → Row) :
    Nat.card (Set.range (fun w : Fin n → Residue => fun i => describe (reference i) (w i))) =
      4 ^ n := by
  rw [Nat.card_range_of_injective (registered_rows_injective reference), Nat.card_eq_fintype_card,
    Fintype.card_pi_const]
  simp [Residue]

/-- Rotating the registered reference frames and descriptor rows together
identifies precisely the same cyclic glucan words as rotating residue states. -/
theorem glucan_cyclic_registration_iff {n : ℕ} (left right : Fin n → Row)
    (u v : Fin n → Residue) :
    (∃ shift : Fin n, right = left ∘ finCycle shift ∧
      ∀ i, describe (right i) (v i) = describe (left (finCycle shift i)) (u (finCycle shift i))) ↔
    ∃ shift : Fin n, right = left ∘ finCycle shift ∧ v = u ∘ finCycle shift := by
  apply exists_congr
  intro shift
  apply and_congr_right
  intro frames
  apply cyclic_descriptor_shift_iff (fun i => describe (left i)) (fun i => describe (right i))
    _ shift _ u v
  · intro i s t same
    simpa only [decodePair_describe _ (by decide : (1 : Fin 5) ≠ 0)] using
      congrArg (decodePair (right i) 1) same
  · intro i
    exact congrArg describe (congrFun frames i)

/-- Arithmetic model for the graph-derived moment identities. The input counts
O2, O3, O4 and O6 acceptors in that order. The outputs are the residue count,
mean macrocycle length, length variance and longest-macrocycle multiplicity. -/
def mixedAcceptorStatistics : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (n₂, n₃, n₄, n₆) =>
    let n := n₂ + n₃ + n₄ + n₆
    (n, 5 * n + n₆, 4 * n₂ + n₃ + n₆, 2 ^ n₄)

/-- Inverse on statistics satisfying the four moment identities. -/
def recoverAcceptorCounts : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (n, mean, variance, longest) =>
    let n₄ := longest.log2
    let n₆ := mean - 5 * n
    let n₂ := (variance + n₄ - n) / 3
    (n₂, n - n₂ - n₄ - n₆, n₄, n₆)

theorem recover_mixed_acceptor_counts :
    Function.LeftInverse recoverAcceptorCounts mixedAcceptorStatistics := by
  rintro ⟨n₂, n₃, n₄, n₆⟩
  dsimp only [mixedAcceptorStatistics, recoverAcceptorCounts]
  rw [Nat.log2_two_pow]
  congr 1
  · omega
  · congr 1
    · omega
    · congr 1
      omega

/-- Once the graph supplies the stated moment identities, the four observations
distinguish every pair of acceptor-count quadruples. -/
theorem mixed_acceptor_statistics_injective : Function.Injective mixedAcceptorStatistics :=
  recover_mixed_acceptor_counts.injective

assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.recover_mixed_acceptor_counts
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.mixed_acceptor_statistics_injective
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.registeredEquiv
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.cyclic_descriptor_shift_iff
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.decodePair_describe
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.realizable_row_iff
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.descriptor_distance
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.locants_identify_iff
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.registered_locants_iff
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.registered_rows_injective
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.registered_row_count
assert_kernel_only TetraStereo.Combinatorics.CyclicGlucanDescriptors.glucan_cyclic_registration_iff

end TetraStereo.Combinatorics.CyclicGlucanDescriptors
