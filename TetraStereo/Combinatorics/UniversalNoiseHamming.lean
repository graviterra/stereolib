import TetraStereo.KernelOnly
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

/-!
# Exact deterministic messages across a binary cut

Each side can present any sign pattern on the shared sites. The receiver
must decide, for every pair of patterns, if at most t sites disagree.
Until t reaches the total number of sites, no two sender patterns have
the same continuations, even though their Hamming balls can overlap.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hamming
open scoped symmDiff

/-- Two translates give the same continuations exactly when their center
difference acts by a right translation preserving the allowed differences.
No finiteness or commutativity assumption is needed. -/
theorem section_eq_iff {G : Type*} [AddGroup G] (D : Set G) (x x' : G) :
    {y | y-x ∈ D} = {y | y-x' ∈ D} ↔ ∀ d, d ∈ D ↔ d+(x-x') ∈ D := by
  constructor
  · intro eq d
    have h := Set.ext_iff.mp eq (d+x)
    change d+x-x ∈ D ↔ d+x-x' ∈ D at h
    rwa [add_sub_cancel_right,add_sub_assoc] at h
  intro stab
  ext y
  change y-x ∈ D ↔ y-x' ∈ D
  simpa only [sub_add_sub_cancel] using stab (y-x)

variable {ι : Type*} [DecidableEq ι]

def ball (t : ℕ) (x : Finset ι) : Set (Finset ι) :=
  {y | (x ∆ y).card ≤ t}

theorem live (t : ℕ) (x : Finset ι) : (ball t x).Nonempty := by
  refine ⟨x,?_⟩
  change (x ∆ x).card ≤ t
  rw [Finset.symmDiff_eq_empty.mpr rfl, Finset.card_empty]
  exact Nat.zero_le _

variable [Fintype ι] {t : ℕ}

/-- Flip as many agreeing sites as possible within budget at x.
Every flip adds a new disagreement with x'. -/
theorem separate (ht : t < Fintype.card ι) {x x' : Finset ι} (ne : x ≠ x') :
    ∃ y, y ∈ ball t x ∧ y ∉ ball t x' := by
  let D := x' ∆ x
  have pos : 0 < D.card := Finset.card_pos.mpr (Finset.symmDiff_nonempty.mpr ne.symm)
  obtain ⟨S,sub,count⟩ := Finset.exists_subset_card_eq (min_le_right t Dᶜ.card)
  have dis : Disjoint D S := Finset.disjoint_left.mpr fun _ hd hs =>
    (Finset.mem_compl.mp (sub hs)) hd
  refine ⟨x ∆ S,?_,?_⟩
  · change (x ∆ (x ∆ S)).card ≤ t
    rw [symmDiff_symmDiff_cancel_left,count]
    exact min_le_left _ _
  change ¬ (x' ∆ (x ∆ S)).card ≤ t
  rw [← symmDiff_assoc,Finset.symmDiff_eq_union dis,Finset.card_union_of_disjoint dis,count]
  have total := Finset.card_add_card_compl D
  omega

theorem ball_injective (ht : t < Fintype.card ι) :
    Function.Injective (ball (ι := ι) t) := by
  intro x x' eq
  by_contra ne
  obtain ⟨y,yes,no⟩ := separate ht ne
  exact no (eq ▸ yes)

theorem ball_univ (ht : Fintype.card ι ≤ t) (x : Finset ι) : ball t x = Set.univ := by
  exact Set.eq_univ_of_forall fun y => (Finset.card_le_univ (x ∆ y)).trans ht

variable {M : Type*}

def Correct (t : ℕ) (encode : Finset ι → M) (decode : M → Finset ι → Bool) : Prop :=
  ∀ x y, decode (encode x) y = true ↔ y ∈ ball t x

theorem encoder_injective (ht : t < Fintype.card ι)
    {encode : Finset ι → M} {decode : M → Finset ι → Bool} (ok : Correct t encode decode) :
    Function.Injective encode := by
  intro x x' eq
  apply ball_injective ht
  ext y
  rw [← ok,← ok,eq]

/-- The exact minimum number of distinct messages, including the empty cut. -/
theorem message_iff (ι M : Type*) [DecidableEq ι] [Fintype ι] [Fintype M] (t : ℕ) :
    (∃ (encode : Finset ι → M) (decode : M → Finset ι → Bool), Correct t encode decode) ↔
      (if t < Fintype.card ι then 2 ^ Fintype.card ι else 1) ≤ Fintype.card M := by
  classical
  split
  · rename_i ht
    rw [← Fintype.card_finset]
    constructor
    · rintro ⟨encode,decode,ok⟩
      exact Fintype.card_le_of_injective encode (encoder_injective ht ok)
    intro large
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le large
    refine ⟨e,fun m y => decide (∃ x, e x = m ∧ y ∈ ball t x),?_⟩
    intro x y
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨x',eq,h⟩
      exact e.injective eq ▸ h
    exact fun h => ⟨x,rfl,h⟩
  rename_i ht
  constructor
  · rintro ⟨encode,_,_⟩
    exact Fintype.card_pos_iff.mpr ⟨encode ∅⟩
  intro nonempty
  obtain ⟨m⟩ := Fintype.card_pos_iff.mp nonempty
  refine ⟨fun _ => m, fun _ _ => true,?_⟩
  intro x y
  rw [ball_univ (le_of_not_gt ht)]
  exact iff_of_true rfl (Set.mem_univ y)

assert_kernel_only section_eq_iff
assert_kernel_only live
assert_kernel_only separate
assert_kernel_only ball_injective
assert_kernel_only ball_univ
assert_kernel_only encoder_injective
assert_kernel_only message_iff
end TetraStereo.Combinatorics.Universal.Noise.Hamming
