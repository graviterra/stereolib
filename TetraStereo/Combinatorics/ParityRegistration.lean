import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import TetraStereo.KernelOnly

/-! # Arbitrarily large minimal failures of joint feature registration

A site is addressed by a subset of the coordinate indices. Each coordinate
is a complete binary feature. One further feature records even cardinality
in the source and odd cardinality in the target. A single site map must
match all retained features. The lifting theorem states explicitly which
permutations of a chemical site system are required for this construction.
-/

namespace TetraStereo.Combinatorics.ParityRegistration

variable {ι X : Type*} [DecidableEq ι]

/-- The extra channel is `none`; the coordinate channels are `some i`. -/
def reading (target : Bool) (channel : Option ι) (s : Finset ι) : Prop :=
  match channel with
  | some i => i ∈ s
  | none => s.card % 2 = (if target then 1 else 0)

def Matches (address : X → Finset ι) (keep : Set (Option ι)) (f : X → X) : Prop :=
  ∀ x c, c ∈ keep → (reading false c (address x) ↔ reading true c (address (f x)))

def flip (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

private theorem flip_twice (i : ι) (s : Finset ι) : flip i (flip i s) = s := by
  by_cases hi : i ∈ s
  · simp [flip, hi]
  · simp [flip, hi, Finset.erase_insert hi]

/-- An actual permutation, available on the complete address cube. -/
def flipPerm (i : ι) : Equiv.Perm (Finset ι) :=
  ⟨flip i, flip i, flip_twice i, flip_twice i⟩

private theorem parity_after_flip (i : ι) (s : Finset ι) :
    reading false none s ↔ reading true none (flip i s) := by
  by_cases hi : i ∈ s
  · have pos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
    simp only [reading, flip, if_pos hi, Finset.card_erase_of_mem hi, Bool.false_eq_true,
      if_false, if_true]
    omega
  · simp only [reading, flip, if_neg hi, Finset.card_insert_of_notMem hi, Bool.false_eq_true,
      if_false, if_true]
    omega

omit [DecidableEq ι] in
/-- Even without a bijectivity requirement, a single mapped site cannot
preserve its address and reverse the value of its parity channel. -/
theorem full_fails [Nonempty X] (address : X → Finset ι) (f : X → X) :
    ¬ Matches address Set.univ f := by
  intro agrees
  obtain ⟨x⟩ := ‹Nonempty X›
  have same : address x = address (f x) :=
    Finset.ext (fun i => agrees x (some i) (Set.mem_univ _))
  have h := agrees x none (Set.mem_univ _)
  simp only [reading, Bool.false_eq_true, if_false, if_true, ← same] at h
  omega

/-- Any site system admitting identity and one lift of each coordinate flip
has an exact characterization of the subfamilies with a common permitted
registration. No commutation or surjectivity hypothesis on the lifts is needed. -/
theorem permitted_match_iff_proper [Nonempty X] (address : X → Finset ι)
    (allowed : Set (Equiv.Perm X)) (hid : Equiv.refl X ∈ allowed)
    (lift : ∀ i, ∃ e ∈ allowed, ∀ x, address (e x) = flip i (address x))
    (keep : Set (Option ι)) :
    (∃ e ∈ allowed, Matches address keep e) ↔ keep ≠ Set.univ := by
  classical
  constructor
  · rintro ⟨e, _, he⟩ rfl
    exact full_fails address e he
  · intro proper
    have missing : ∃ c, c ∉ keep := by
      by_contra! all
      exact proper (Set.eq_univ_of_forall all)
    obtain ⟨c, absent⟩ := missing
    cases c with
    | none =>
      refine ⟨Equiv.refl X, hid, ?_⟩
      intro x c hc
      cases c with
      | none => exact (absent hc).elim
      | some j => rfl
    | some i =>
      obtain ⟨e, he, move⟩ := lift i
      refine ⟨e, he, ?_⟩
      intro x c hc
      rw [move]
      cases c with
      | none => exact parity_after_flip i (address x)
      | some j =>
        have ji : j ≠ i := fun eq => absent (eq ▸ hc)
        by_cases hi : i ∈ address x <;> simp [reading, flip, hi, ji]

/-- On r coordinates this gives a minimal bad family of r+1 binary
channels even when the reader admits every permutation of the 2^r sites. -/
theorem cube_match_iff_proper (keep : Set (Option ι)) :
    (∃ e : Equiv.Perm (Finset ι), Matches id keep e) ↔ keep ≠ Set.univ := by
  simpa using permitted_match_iff_proper (id : Finset ι → Finset ι) Set.univ
    (Set.mem_univ _) (fun i => ⟨flipPerm i, Set.mem_univ _, fun _ => rfl⟩) keep

theorem finite_sizes (r : ℕ) :
    Fintype.card (Option (Fin r)) = r+1 ∧ Fintype.card (Finset (Fin r)) = 2^r := by
  simp

assert_kernel_only TetraStereo.Combinatorics.ParityRegistration.full_fails
assert_kernel_only TetraStereo.Combinatorics.ParityRegistration.permitted_match_iff_proper
assert_kernel_only TetraStereo.Combinatorics.ParityRegistration.cube_match_iff_proper
assert_kernel_only TetraStereo.Combinatorics.ParityRegistration.finite_sizes

end TetraStereo.Combinatorics.ParityRegistration
