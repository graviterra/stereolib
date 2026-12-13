import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Find
import TetraStereo.KernelOnly

/-! # Pairwise restrictions and coordinate blocks of Boolean states

On finitely many coordinates a relation is closed under majority exactly
when it is determined by its projections to at most two coordinates.
In such a relation, every nonconstant block of equal or opposite coordinates
can change by itself between some two states. Thus observing a fixed set
of coordinates identifies every state exactly when it meets every such block.
-/

namespace TetraStereo.Combinatorics.ContactMajority

variable {I : Type*} {R : Set (I → Bool)}

def vote (a b c : Bool) : Bool := if a = b then a else c

def majority (x y z : I → Bool) : I → Bool := fun i => vote (x i) (y i) (z i)

def Closed (R : Set (I → Bool)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, majority x y z ∈ R

/-- Repeated indices test unary projections. The empty projection tests
nonemptiness, covering the case of an empty coordinate type as well. -/
def Fits (R : Set (I → Bool)) (t : I → Bool) : Prop :=
  R.Nonempty ∧ ∀ i j, ∃ w ∈ R, w i = t i ∧ w j = t j

private theorem two_votes : ∀ a b c d e f : Bool,
    (a = vote a b c ∧ d = vote d e f) ∨
    (b = vote a b c ∧ e = vote d e f) ∨
    (c = vote a b c ∧ f = vote d e f) := by decide

theorem majority_fits {x y z : I → Bool} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) :
    Fits R (majority x y z) := by
  refine ⟨⟨x, hx⟩, fun i j => ?_⟩
  rcases two_votes (x i) (y i) (z i) (x j) (y j) (z j) with h | h | h
  · exact ⟨x, hx, h⟩
  · exact ⟨y, hy, h⟩
  · exact ⟨z, hz, h⟩

/-- A state matching the target on a finite set plus one designated coordinate.
At each step two witnesses match the old set, and a third matches both the
new coordinate and the designated one. -/
theorem realize_finite (closed : Closed R) {t : I → Bool} (fit : Fits R t)
    (s : Finset I) (i : I) :
    ∃ w ∈ R, w i = t i ∧ ∀ j ∈ s, w j = t j := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    obtain ⟨w, hw, hi, _⟩ := fit.2 i i
    exact ⟨w, hw, hi, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨x, hx, xi, xs⟩ := ih i
    obtain ⟨y, hy, ya, ys⟩ := ih a
    obtain ⟨z, hz, zi, za⟩ := fit.2 i a
    refine ⟨majority x y z, closed x hx y hy z hz, ?_, ?_⟩
    · simp [majority, vote, xi, zi]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [majority, vote, ya, za]
      · simp [majority, vote, xs j hj, ys j hj]

/-- Two coordinates belong to the same block when they induce the same
partition of the admissible states. Constant coordinates will be ignored. -/
def SameBlock (R : Set (I → Bool)) (i j : I) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, (x i = y i ↔ x j = y j)

def Varies (R : Set (I → Bool)) (i : I) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, x i ≠ y i

private theorem swap_bits : ∀ a b c d : Bool, (a = c ↔ b = d) ↔ (a = b ↔ c = d) := by
  decide

theorem sameBlock_equivalence (R : Set (I → Bool)) : Equivalence (SameBlock R) := by
  exact ⟨fun _ _ _ _ _ => Iff.rfl,
    fun h x hx y hy => (h x hx y hy).symm,
    fun h k x hx y hy => (h x hx y hy).trans (k x hx y hy)⟩

theorem sameBlock_iff (i j : I) :
    SameBlock R i j ↔ (∀ x ∈ R, x i = x j) ∨ (∀ x ∈ R, x i ≠ x j) := by
  constructor
  · intro h
    by_cases eq : ∃ x ∈ R, x i = x j
    · obtain ⟨x, hx, same⟩ := eq
      exact Or.inl (fun y hy => ((swap_bits _ _ _ _).mp (h x hx y hy)).mp same)
    · exact Or.inr (fun x hx same => eq ⟨x, hx, same⟩)
  · intro h x hx y hy
    apply (swap_bits _ _ _ _).mpr
    rcases h with eq | opp
    · exact iff_of_true (eq x hx) (eq y hy)
    · exact iff_of_false (opp x hx) (opp y hy)

/-- A fixed set of observed bits separates all admissible states. -/
def Identifies (R : Set (I → Bool)) (S : Set I) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, (∀ i ∈ S, x i = y i) → x = y

variable [Fintype I]

theorem closed_iff_projections :
    Closed R ↔ ∀ t, t ∈ R ↔ Fits R t := by
  constructor
  · intro closed t
    refine ⟨fun ht => ⟨⟨t, ht⟩, fun _ _ => ⟨t, ht, rfl, rfl⟩⟩, ?_⟩
    intro fit
    by_cases h : Nonempty I
    · obtain ⟨i⟩ := h
      obtain ⟨w, hw, _, matchAll⟩ := realize_finite closed fit Finset.univ i
      have eq : w = t := funext fun j => matchAll j (Finset.mem_univ j)
      exact eq ▸ hw
    · obtain ⟨w, hw⟩ := fit.1
      have eq : w = t := funext fun j => (h ⟨j⟩).elim
      exact eq ▸ hw
  · intro proj x hx y hy z hz
    exact (proj _).mpr (majority_fits hx hy hz)

def differences (x y : I → Bool) : Finset I :=
  Finset.univ.filter (fun j => x j ≠ y j)

private theorem differs {x y : I → Bool} {j : I} :
    j ∈ differences x y ↔ x j ≠ y j := by simp [differences]

private theorem differences_comm (x y : I → Bool) : differences x y = differences y x := by
  ext j
  exact differs.trans (ne_comm.trans differs.symm)

/-- If z differs from x at i, the majority with a closest pair x,y still
differs there. Its difference set from x is a subset of the original one,
so minimality forces the whole set to survive. -/
private theorem forced_difference (closed : Closed R) {x y : I → Bool} {i : I}
    (hx : x ∈ R) (hy : y ∈ R) (hi : x i ≠ y i)
    (minimal : ∀ z ∈ R, x i ≠ z i → (differences x y).card ≤ (differences x z).card)
    (z : I → Bool) (hz : z ∈ R) (ne : x i ≠ z i) {j : I} (hj : x j ≠ y j) :
    x j ≠ z j := by
  have sub : differences x (majority x y z) ⊆ differences x y := by
    intro k hk
    apply differs.mpr
    intro same
    exact (differs.mp hk) (by simp [majority, vote, same])
  have h := minimal _ (closed x hx y hy z hz) (by simpa [majority, vote, hi] using ne)
  have eq := Finset.eq_of_subset_of_card_le sub h
  have mem : j ∈ differences x (majority x y z) := eq.symm ▸ (differs.mpr hj)
  simpa [majority, vote, hj] using differs.mp mem

private theorem track_bits : ∀ a b c d e f : Bool, a ≠ b → d ≠ e →
    (a ≠ c → d ≠ f) → (b ≠ c → e ≠ f) → (a = c ↔ d = f) := by decide

/-- Each varying block can change alone between two admissible states. -/
theorem isolated_block (closed : Closed R) (i : I) (varies : Varies R i) :
    ∃ x ∈ R, ∃ y ∈ R, x i ≠ y i ∧ ∀ j, (x j ≠ y j ↔ SameBlock R i j) := by
  classical
  obtain ⟨u, hu, v, hv, ne⟩ := varies
  have ex : ∃ n, ∃ x ∈ R, ∃ y ∈ R, x i ≠ y i ∧ (differences x y).card = n :=
    ⟨_, u, hu, v, hv, ne, rfl⟩
  obtain ⟨x, hx, y, hy, hi, dist⟩ := Nat.find_spec ex
  have low (a : I → Bool) (ha : a ∈ R) (b : I → Bool) (hb : b ∈ R) (h : a i ≠ b i) :
      Nat.find ex ≤ (differences a b).card := Nat.find_min' ex ⟨a, ha, b, hb, h, rfl⟩
  refine ⟨x, hx, y, hy, hi, fun j => ⟨?_, fun same eq => hi ((same x hx y hy).mpr eq)⟩⟩
  intro hj
  have track (z : I → Bool) (hz : z ∈ R) : x i = z i ↔ x j = z j := by
    refine track_bits _ _ _ _ _ _ hi hj ?_ ?_
    · intro h
      exact forced_difference closed hx hy hi
        (fun w hw diff => dist.trans_le (low x hx w hw diff)) z hz h hj
    · intro h
      exact forced_difference closed hy hx hi.symm
        (fun w hw diff => by rw [differences_comm y x, dist]; exact low y hy w hw diff)
        z hz h hj.symm
  intro a ha b hb
  apply (swap_bits _ _ _ _).mpr
  exact ((swap_bits _ _ _ _).mp (track a ha)).symm.trans ((swap_bits _ _ _ _).mp (track b hb))

/-- Exact fixed observation criterion, including empty and singleton relations. -/
theorem identifies_iff_hits (closed : Closed R) (S : Set I) :
    Identifies R S ↔ ∀ i, Varies R i → ∃ j ∈ S, SameBlock R i j := by
  constructor
  · intro exactS i varies
    obtain ⟨x, hx, y, hy, ne, block⟩ := isolated_block closed i varies
    by_contra miss
    have eq := exactS x hx y hy (by
      intro j hj
      by_contra diff
      exact miss ⟨j, hj, (block j).mp diff⟩)
    exact ne (congrFun eq i)
  · intro hits x hx y hy same
    funext i
    by_contra ne
    obtain ⟨j, hj, block⟩ := hits i ⟨x, hx, y, hy, ne⟩
    exact ne ((block x hx y hy).mpr (same j hj))

/-- A sensor may reveal several coordinates through a single reading.
Assume equality of its readings is exactly agreement on its assigned
coordinates, only for states in the relation. -/
theorem panel_iff_hits {J : Type*} {Y : J → Type*} (closed : Closed R)
    (K : J → Set I) (O : (q : J) → (I → Bool) → Y q)
    (reads : ∀ q, ∀ x ∈ R, ∀ y ∈ R, (O q x = O q y ↔ ∀ j ∈ K q, x j = y j))
    (panel : Set J) :
    (∀ x ∈ R, ∀ y ∈ R, (∀ q ∈ panel, O q x = O q y) → x = y) ↔
      ∀ i, Varies R i → ∃ q ∈ panel, ∃ j ∈ K q, SameBlock R i j := by
  let S : Set I := {j | ∃ q ∈ panel, j ∈ K q}
  constructor
  · intro exactP i varies
    have obs : Identifies R S := by
      intro x hx y hy same
      apply exactP x hx y hy
      intro q hq
      exact (reads q x hx y hy).mpr (fun j hj => same j ⟨q, hq, hj⟩)
    obtain ⟨j, ⟨q, hq, hj⟩, block⟩ := (identifies_iff_hits closed S).mp obs i varies
    exact ⟨q, hq, j, hj, block⟩
  · intro hits x hx y hy same
    have obs : Identifies R S := by
      apply (identifies_iff_hits closed S).mpr
      intro i varies
      obtain ⟨q, hq, j, hj, block⟩ := hits i varies
      exact ⟨j, ⟨q, hq, hj⟩, block⟩
    apply obs x hx y hy
    rintro j ⟨q, hq, hj⟩
    exact (reads q x hx y hy).mp (same q hq) j hj

assert_kernel_only TetraStereo.Combinatorics.ContactMajority.majority_fits
assert_kernel_only TetraStereo.Combinatorics.ContactMajority.realize_finite
assert_kernel_only TetraStereo.Combinatorics.ContactMajority.sameBlock_equivalence
assert_kernel_only TetraStereo.Combinatorics.ContactMajority.sameBlock_iff
assert_kernel_only TetraStereo.Combinatorics.ContactMajority.closed_iff_projections
assert_kernel_only TetraStereo.Combinatorics.ContactMajority.isolated_block
assert_kernel_only TetraStereo.Combinatorics.ContactMajority.identifies_iff_hits
assert_kernel_only TetraStereo.Combinatorics.ContactMajority.panel_iff_hits

end TetraStereo.Combinatorics.ContactMajority
