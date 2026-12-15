import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Card
import TetraStereo.KernelOnly

/-! # Independent differences on disjoint pairs

Work in additive notation with x + x = 0. A span is the finite set of
possible subset sums of the differences already chosen. Each new independent
difference doubles this set by adding a second coset.
-/

namespace TetraStereo.Combinatorics.ContactPairExchange

open Finset

variable {G I : Type*} [AddCommGroup G] [DecidableEq G]

def Closed (V : Finset G) : Prop :=
  0 ∈ V ∧ ∀ ⦃x y⦄, x ∈ V → y ∈ V → x + y ∈ V

def extend (a : G) (V : Finset G) : Finset G :=
  V ∪ V.image (· + a)

variable (two : ∀ x : G, x + x = 0)

include two

omit [DecidableEq G] in
private theorem twice (x y : G) : x + y + y = x := by
  rw [add_assoc, two, add_zero]

private theorem mem_extend (a x : G) (V : Finset G) :
    x ∈ extend a V ↔ x ∈ V ∨ x + a ∈ V := by
  rw [extend, mem_union]
  apply or_congr_right
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rwa [twice two]
  · intro hx
    exact mem_image.mpr ⟨x + a, hx, twice two x a⟩

/-- Three unused indices lie in a common coset of the old span. At least
two lie in the same coset of the span after omitting one difference. -/
theorem three_spares {V : Finset G} (closed : Closed V) (a x y z : G)
    (xy : x + y ∈ extend a V) (xz : x + z ∈ extend a V) :
    x + y ∈ V ∨ x + z ∈ V ∨ y + z ∈ V := by
  rcases (mem_extend two _ _ _).mp xy with h | h
  · exact .inl h
  rcases (mem_extend two _ _ _).mp xz with k | k
  · exact .inr (.inl k)
  have both := closed.2 h k
  rw [add_add_add_comm, two, add_zero, add_add_add_comm, two, zero_add] at both
  exact .inr (.inr both)

/-- For endpoints i,j and spares s,t take a=i+j, b=i+s and c=j+t.
The condition on a+b+c is precisely s+t in the remaining span. -/
theorem cross_independent {V : Finset G} (closed : Closed V) {a b c : G}
    (old : a ∉ V) (outside : b ∉ extend a V) (agree : b + c + a ∈ V) :
    b ∉ V ∧ c ∉ extend b V := by
  rw [mem_extend two] at outside ⊢
  refine ⟨fun h => outside (.inl h), ?_⟩
  rintro (hc | hc)
  · have hit := closed.2 agree hc
    rw [add_right_comm, twice two] at hit
    exact outside (.inr hit)
  · have hit := closed.2 agree hc
    rw [add_comm c b, add_comm (b + c) a, twice two] at hit
    exact old hit

private theorem closed_extend {V : Finset G} (closed : Closed V) (a : G) :
    Closed (extend a V) := by
  refine ⟨(mem_extend two _ _ _).mpr (.inl closed.1), ?_⟩
  intro x y hx hy
  rw [mem_extend two] at hx hy ⊢
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact .inl (closed.2 hx hy)
  · exact .inr (by rw [add_assoc]; exact closed.2 hx hy)
  · exact .inr (by rw [add_right_comm]; exact closed.2 hx hy)
  · have hh := closed.2 hx hy
    rw [add_add_add_comm, two, add_zero] at hh
    exact .inl hh

private theorem size_extend {V : Finset G} (closed : Closed V) {a : G} (ha : a ∉ V) :
    (extend a V).card = V.card * 2 := by
  have sep : Disjoint V (V.image (· + a)) := by
    apply disjoint_left.mpr
    intro x hx him
    obtain ⟨y, hy, rfl⟩ := mem_image.mp him
    have h := closed.2 hy hx
    rw [← add_assoc, two, zero_add] at h
    exact ha h
  rw [extend, card_union_of_disjoint sep,
    card_image_iff.mpr (fun _ _ _ _ he => add_right_cancel he), Nat.mul_two]


omit two

variable [DecidableEq I]

/-- An independent matching of n pairs. The two sets are the used indices
and the set of all binary subset sums of the paired differences. The
inductive rule forbids both endpoint reuse and a dependent difference. -/
inductive Matching (f : I → G) : ℕ → Finset I → Finset G → Prop
  | empty : Matching f 0 ∅ {0}
  | pair {n : ℕ} {A : Finset I} {W : Finset G} {i j : I} :
      Matching f n A W → i ∉ A → j ∉ A → i ≠ j → f i + f j ∉ W →
      Matching f (n + 1) (insert i (insert j A)) (extend (f i + f j) W)

variable {f : I → G} {n : ℕ} {A : Finset I} {W : Finset G}

include two

theorem counts (h : Matching f n A W) :
    A.card = 2 * n ∧ Closed W ∧ W.card = 2 ^ n := by
  induction h with
  | empty =>
    refine ⟨by simp, ⟨by simp, ?_⟩, by simp⟩
    intro x y hx hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy, zero_add]
    exact mem_singleton_self _
  | pair h hi hj ne new ih =>
    refine ⟨?_, closed_extend two ih.2.1 _, ?_⟩
    · rw [card_insert_of_notMem (by simp [ne, hi]), card_insert_of_notMem hj, ih.1]
      omega
    · rw [size_extend two ih.2.1 new, ih.2.2, Nat.pow_succ]

private theorem commute (a b : G) (V : Finset G) :
    extend a (extend b V) = extend b (extend a V) := by
  ext x
  simp only [mem_extend two]
  rw [add_right_comm x a b]
  simp only [or_assoc, or_left_comm]

/-- Expose the pair incident to any used index, retaining independence of
the remaining matching. This permits an exchange at any chosen pair. -/
theorem expose (h : Matching f n A W) (i : I) (hi : i ∈ A) :
    ∃ m B V j, n = m + 1 ∧ A = insert i (insert j B) ∧ W = extend (f i + f j) V ∧
      Matching f m B V ∧ i ∉ B ∧ j ∉ B ∧ i ≠ j ∧ f i + f j ∉ V := by
  induction h with
  | empty => simp at hi
  | @pair n A W a b h ha hb ne new ih =>
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨n, A, W, b, rfl, rfl, rfl, h, ha, hb, ne, new⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨n, A, W, a, rfl, insert_comm a i A, by rw [add_comm (f i)],
        h, hb, ha, ne.symm, by rwa [add_comm (f i)]⟩
    obtain ⟨m, B, V, j, rfl, rfl, rfl, sub, iu, ju, ij, prev⟩ := ih hi
    simp only [mem_insert, not_or] at ha hb
    rw [mem_extend two, not_or] at new
    refine ⟨m + 1, insert a (insert b B), extend (f a + f b) V, j, rfl,
      ?_, commute two _ _ _, .pair sub ha.2.2 hb.2.2 ne new.1, ?_, ?_, ij, ?_⟩
    · ext k
      simp only [mem_insert, or_left_comm]
    · simp [Ne.symm ha.1, Ne.symm hb.1, iu]
    · simp [Ne.symm ha.2.1, Ne.symm hb.2.1, ju]
    · rw [mem_extend two, not_or, add_comm (f i + f j)]
      exact ⟨prev, new.2⟩


private theorem outside_spares (closed : Closed W)
    (inside : ∀ s ∉ A, ∀ t ∉ A, f s + f t ∈ W)
    (miss : ∃ i j, f i + f j ∉ W) {x : I} (hx : x ∉ A) :
    ∃ i ∈ A, ∀ s ∉ A, f i + f s ∉ W := by
  have any : ∃ i, f i + f x ∉ W := by
    by_contra no
    obtain ⟨i, j, bad⟩ := miss
    have yes (k : I) : f k + f x ∈ W := by
      by_contra hn
      exact no ⟨k, hn⟩
    have hit := closed.2 (yes i) (yes j)
    rw [add_add_add_comm, two, add_zero] at hit
    exact bad hit
  obtain ⟨i, hi⟩ := any
  refine ⟨i, by by_contra hn; exact hi (inside i hn x hx), ?_⟩
  intro s hs hit
  have bad := closed.2 hit (inside x hx s hs)
  rw [add_add_add_comm, two, add_zero] at bad
  exact hi bad

/-- Augment any independent matching with three unused indices and at least
one missing difference. A direct extension or a single pair split suffices. -/
theorem augment [Fintype I] (h : Matching f n A W) (room : 2 < Aᶜ.card)
    (miss : ∃ i j, f i + f j ∉ W) :
    ∃ B V, Matching f (n + 1) B V := by
  have closed := (counts two h).2.1
  by_cases inside : ∀ s ∉ A, ∀ t ∉ A, f s + f t ∈ W
  · obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := Finset.two_lt_card_iff.mp room
    rw [mem_compl] at hx hy hz
    obtain ⟨i, hi, out⟩ := outside_spares two closed inside miss hx
    obtain ⟨m, B, V, j, rfl, rfl, rfl, sub, iu, ju, ij, old⟩ := expose two h i hi
    have base := (counts two sub).2.1
    have good : ∃ s t, s ∉ insert i (insert j B) ∧ t ∉ insert i (insert j B) ∧
        s ≠ t ∧ f s + f t ∈ V := by
      rcases three_spares two base _ _ _ _ (inside x hx y hy) (inside x hx z hz)
        with a | b | c
      · exact ⟨x, y, hx, hy, xy, a⟩
      · exact ⟨x, z, hx, hz, xz, b⟩
      · exact ⟨y, z, hy, hz, yz, c⟩
    obtain ⟨s, t, hs, ht, st, same⟩ := good
    have agree : f i + f s + (f j + f t) + (f i + f j) ∈ V := by
      rw [add_add_add_comm (f i) (f s) (f j) (f t), add_right_comm, two, zero_add]
      exact same
    obtain ⟨first, second⟩ := cross_independent two base old (out s hs) agree
    simp only [mem_insert, not_or] at hs ht
    have one := Matching.pair sub iu hs.2.2 (Ne.symm hs.1) first
    exact ⟨_, _, .pair one (by simp [ij.symm, Ne.symm hs.2.1, ju])
      (by simp [ht.1, st.symm, ht.2.2]) (Ne.symm ht.2.1) second⟩
  · by_contra none
    apply inside
    intro s hs t ht
    by_contra new
    have st : s ≠ t := by
      intro eq
      rw [eq, two] at new
      exact new closed.1
    exact none ⟨_, _, .pair h hs ht st new⟩



/-- Even when the ambient group is larger, a lower bound on the size of
every closed set containing all differences suffices to find n pairs. -/
theorem rank_at_least [Fintype I] (f : I → G) (n : ℕ)
    (room : 2 * n + 1 ≤ Fintype.card I)
    (large : ∀ V, Closed V → (∀ i j, f i + f j ∈ V) → 2 ^ n ≤ V.card) :
    ∃ A W, Matching f n A W := by
  induction n with
  | zero => exact ⟨_, _, .empty⟩
  | succ n ih =>
    have lt : 2 ^ n < (2 : ℕ) ^ (n + 1) := Nat.pow_lt_pow_right (by decide) n.lt_succ_self
    obtain ⟨A, W, h⟩ := ih (by omega) (fun V hc hd => lt.le.trans (large V hc hd))
    obtain ⟨ca, closed, cw⟩ := counts two h
    apply augment two h
    · rw [card_compl, ca]
      omega
    · by_contra no
      have all (i j : I) : f i + f j ∈ W := by
        by_contra bad
        exact no ⟨i, j, bad⟩
      have le := large W closed all
      rw [cw] at le
      exact lt.not_ge le

/-- In a group of order 2^r and exponent two, affine spanning means that
the pair differences generate the entire group under addition. If at least
2r+1 indices are supplied, some r disjoint pairs form a difference basis.
In particular, repeated values of f are allowed. -/
theorem affine_spanning [Fintype I] [Fintype G] (f : I → G) (r : ℕ)
    (order : Fintype.card G = 2 ^ r) (room : 2 * r + 1 ≤ Fintype.card I)
    (span : ∀ V, Closed V → (∀ i j, f i + f j ∈ V) → V = univ) :
    ∃ A, A.card = 2 * r ∧ Matching f r A univ := by
  obtain ⟨A, W, h⟩ := rank_at_least two f r room (by
    intro V hc hd
    rw [span V hc hd, card_univ, order])
  obtain ⟨ca, _, cw⟩ := counts two h
  have eq := W.eq_univ_of_card (cw.trans order.symm)
  exact ⟨A, ca, eq ▸ h⟩

end TetraStereo.Combinatorics.ContactPairExchange

assert_kernel_only TetraStereo.Combinatorics.ContactPairExchange.three_spares
assert_kernel_only TetraStereo.Combinatorics.ContactPairExchange.cross_independent
assert_kernel_only TetraStereo.Combinatorics.ContactPairExchange.counts
assert_kernel_only TetraStereo.Combinatorics.ContactPairExchange.expose
assert_kernel_only TetraStereo.Combinatorics.ContactPairExchange.augment
assert_kernel_only TetraStereo.Combinatorics.ContactPairExchange.rank_at_least
assert_kernel_only TetraStereo.Combinatorics.ContactPairExchange.affine_spanning
