import TetraStereo.Combinatorics.UniversalPlaneAdaptive

/-!
# Identifying a table from a small number of distance readings

Each disjoint region that can change independently of its complement
must occur in any correct transcript on the given table. One query
has two endpoints. Conversely, a fixed list that separates a family
admits a decoder. Error bounds apply to the measured quantities
themselves, which may be distances or squared distances.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Transcript
open Plane.Frame
noncomputable section
variable {I J : Type}

def Correct (F : Set (I → I → ℝ)) (P : Policy I) :=
  ∀ T ∈ F, Policy.result T P = T

/-- Only the given table needs a competing table for each support.
The policy may adapt its next pair to all previous real-valued answers. -/
theorem adaptive_lower (F : Set (I → I → ℝ)) (P : Policy I) (ok : Correct F P)
    (T : I → I → ℝ) (hT : T ∈ F) (S : J → I → Prop)
    (disjoint : ∀ j k i, S j i → S k i → j = k)
    (vary : ∀ j, ∃ U ∈ F, U ≠ T ∧ ∀ x y, ¬ S j x → ¬ S j y → U x y = T x y) :
    Nat.card J ≤ 2 * (Policy.trace T P).length := by
  classical
  let es := Policy.trace T P
  let endpoint (s : Bool × Fin es.length) :=
    if s.1 then (es.get s.2).1 else (es.get s.2).2
  have hit (j : J) : ∃ s, S j (endpoint s) := by
    obtain ⟨U,hU,ne,agree⟩ := vary j
    by_contra! miss
    apply ne
    rw [← ok U hU,← ok T hT]
    apply Policy.agree
    intro e he
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (show e ∈ es from he)
    exact agree _ _ (miss (true,k)) (miss (false,k))
  choose slot hslot using hit
  have inj : Function.Injective slot := by
    intro j k e
    apply disjoint j k _ (hslot j)
    rw [e]
    exact hslot k
  simpa [Nat.card_prod, es] using Nat.card_le_card_of_injective _ inj

/-- An exact fixed-list decoder exists iff the answers separate the family.
The construction uses choice and does not charge for finding the decoder. -/
theorem fixed_iff (F : Set (I → I → ℝ)) (es : List (I × I)) :
    (∃ P, Correct F P ∧ ∀ T, Policy.trace T P = es) ↔
    ∀ T ∈ F, ∀ U ∈ F, (∀ e ∈ es, U e.1 e.2 = T e.1 e.2) → U = T := by
  classical
  constructor
  · rintro ⟨P,hP,fixed⟩ T hT U hU known
    rw [← hP U hU,← hP T hT]
    apply Policy.agree
    rw [fixed]
    exact known
  intro sep
  rcases isEmpty_or_nonempty F with empty | nonempty
  · refine ⟨Policy.fixed es (fun _ => 0),?_,fun T => Policy.fixed_trace T _ _⟩
    exact fun T hT => isEmptyElim (⟨T,hT⟩ : F)
  let answers (T : F) := es.map fun e => T.val e.1 e.2
  have inj : Function.Injective answers := by
    intro T U e
    exact Subtype.ext (sep U.val U.property T.val T.property (List.map_inj_left.mp e))
  let d := fun w => (Function.invFun answers w).val
  refine ⟨Policy.fixed es d,?_,fun T => Policy.fixed_trace T es d⟩
  intro T hT
  rw [Policy.fixed_result]
  change (Function.invFun answers (answers ⟨T,hT⟩)).val = T
  rw [Function.leftInverse_invFun inj]

/-- Closed error intervals permit a unique word precisely when each distinct
pair has at least one gap strictly greater than twice its error radius. -/
theorem resolution_iff {W : Type} (f : W → J → ℝ) (ε : J → ℝ) :
    (∀ z : J → ℝ, ∀ a b, (∀ j, |f a j - z j| ≤ ε j) →
      (∀ j, |f b j - z j| ≤ ε j) → a = b) ↔
    ∀ a b, a ≠ b → ∃ j, 2 * ε j < |f a j - f b j| := by
  constructor
  · intro unique a b ne
    by_contra! close
    apply ne
    apply unique (fun j => (f a j + f b j) / 2)
    · intro j
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp (close j)).1,(abs_le.mp (close j)).2]
    intro j
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp (close j)).1,(abs_le.mp (close j)).2]
  intro gaps z a b ha hb
  by_contra ne
  obtain ⟨j,h⟩ := gaps a b ne
  exact (not_le.mpr h) (by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp (ha j)).1,(abs_le.mp (ha j)).2,
      (abs_le.mp (hb j)).1,(abs_le.mp (hb j)).2])

assert_kernel_only adaptive_lower
assert_kernel_only fixed_iff
assert_kernel_only resolution_iff
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Transcript
