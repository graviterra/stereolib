import TetraStereo.Combinatorics.UniversalFlipFanDistinct
import TetraStereo.Combinatorics.UniversalFlipFanFiber
import TetraStereo.Combinatorics.UniversalFlipFanCollision

/-!
# Exact feasibility with distinct fan vertices

At most two tips can share a value of k. A pair with the same value
needs opposite signs and a strict inequality at its flattening limit.
These conditions suffice simultaneously, with the common squared
distance AB fixed at its lower bound. A value occurring once is still
allowed to attain the flattening limit.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip

variable {J : Type}

def NoThree (k : J → ℝ) : Prop :=
  ∀ i j w, i ≠ j → k i = k j → k i = k w → w = i ∨ w = j

def Separates (k : J → ℝ) (b : J → Bool) : Prop :=
  ∀ i j, i ≠ j → k i = k j → b i ≠ b j

theorem separates_iff (k : J → ℝ) : (∃ b, Separates k b) ↔ NoThree k := by
  classical
  constructor
  · rintro ⟨b,h⟩ i j w ne eq ew
    by_contra! bad
    have a := h i j ne eq
    have c := h w i bad.1 ew.symm
    have d := h w j bad.2 (ew.symm.trans eq)
    cases hi : b i <;> cases hj : b j <;> cases hw : b w <;>
      simp [hi,hj,hw] at a c d
  intro no
  let rep (v : Set.range k) := Classical.choose v.property
  let pick (i : J) := rep ⟨k i,⟨i,rfl⟩⟩
  have hit (i : J) : k (pick i) = k i :=
    Classical.choose_spec (show k i ∈ Set.range k from ⟨i,rfl⟩)
  refine ⟨fun i => decide (i = pick i),?_⟩
  intro i j ne eq
  have same : pick i = pick j := congrArg rep (Subtype.ext eq)
  change decide (i = pick i) ≠ decide (j = pick j)
  rw [← same]
  rcases no i j (pick i) ne eq (hit i).symm with a|a
  · simp [a,Ne.symm ne]
  simp [a,ne]

variable {s l L : ℝ} {k : J → ℝ} {p : Fin 3 ⊕ J → V}

theorem separates_of_injective (hs : 0 < s) (hk : ∀ i, 0 < k i)
    (fits : ∀ i, Fits s (k i) (p ∘ cell i)) (inj : Function.Injective p) :
    Separates k (fun i => decide (0 < orient (p ∘ cell i))) := by
  intro i j ne eq
  have sep : p (.inr i) ≠ p (.inr j) := fun e => ne (Sum.inr.inj (inj e))
  have bad := tied_opp (fits i) (show Fits s (k i) (p ∘ cell j) by rw [eq]; exact fits j)
    hs (hk i) sep
  rcases mul_neg_iff.mp bad with ⟨a,b⟩|⟨a,b⟩
  · simp [a,b.not_gt]
  simp [a.not_gt,b]

variable [Nonempty J]

/-- Every marking separating equal parameters is realizable at the
specified s. Weak signs allow a single tip to have zero volume. -/
theorem marked_distinct (hs : 0 < s) (hk : ∀ i, 0 < k i)
    (bound : ∀ i, s ≤ 4-k i) (strict : ∀ i j, i ≠ j → k i = k j → s < 4-k i)
    {b : J → Bool} (sep : Separates k b) :
    ∃ p : Fin 3 ⊕ J → V, Function.Injective p ∧ ∀ i, Fits s (k i) (p ∘ cell i) ∧
      (if b i then 0 ≤ orient (p ∘ cell i) else orient (p ∘ cell i) ≤ 0) := by
  obtain ⟨z⟩ := ‹Nonempty J›
  have small : s < 4 := (bound z).trans_lt (sub_lt_self _ (hk z))
  obtain ⟨p,h⟩ := exists_marked_fan k s hs small hk bound b
  have model : Model s s k p := ⟨s,⟨le_rfl,le_rfl⟩,fun i => (h i).1⟩
  refine ⟨p,(model.injective_iff hs hk).mpr ?_,h⟩
  intro i j ne eq coll
  have a := (h i).1
  have d : Fits s (k i) (p ∘ cell j) := by rw [eq]; exact (h j).1
  have same := (tied_sign a d hs (hk i)).mp coll
  have diff := sep i j ne eq
  have x := (h i).2
  have y := (h j).2
  rw [← same] at y
  apply (strict i j ne eq).ne
  apply (a.flat_iff hs (hk i)).mp
  cases hi : b i <;> cases hj : b j <;>
    simp [hi,hj] at diff x y <;> exact le_antisymm (by assumption) (by assumption)

/-- Exact criterion for labelled vertex injectivity. It concerns
coincident sites, without imposing any segment or steric screen. -/
theorem injective_exists_iff (hl : 0 < l) (hk : ∀ i, 0 < k i) :
    (∃ p, Model l L k p ∧ Function.Injective p) ↔
      l ≤ L ∧ (∀ i, l ≤ 4-k i) ∧ (∀ i j, i ≠ j → k i = k j → l < 4-k i) ∧ NoThree k := by
  constructor
  · rintro ⟨p,⟨s,hs,fits⟩,inj⟩
    have pos := hl.trans_le hs.1
    have le (i) := (fits i).le pos (hk i)
    refine ⟨hs.1.trans hs.2,fun i => hs.1.trans (le i),?_,
      (separates_iff k).mp ⟨_,separates_of_injective pos hk fits inj⟩⟩
    intro i j ne eq
    apply lt_of_le_of_lt hs.1
    apply lt_of_le_of_ne (le i)
    intro flat
    have d : Fits s (k i) (p ∘ cell j) := by rw [eq]; exact fits j
    exact ne (Sum.inr.inj (inj (flat_equal (fits i) d flat)))
  rintro ⟨ord,bound,strict,no⟩
  obtain ⟨b,hb⟩ := (separates_iff k).mpr no
  obtain ⟨p,inj,h⟩ := marked_distinct hl hk bound strict hb
  exact ⟨p,⟨l,⟨le_rfl,ord⟩,fun i => (h i).1⟩,inj⟩

assert_kernel_only separates_iff
assert_kernel_only separates_of_injective
assert_kernel_only marked_distinct
assert_kernel_only injective_exists_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan
