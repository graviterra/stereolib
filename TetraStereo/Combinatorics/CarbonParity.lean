import TetraStereo.Combinatorics.ExactCoverParity

/-! # Weighted parity checks for indexed exact covers

The arithmetic starts after the private equality links in `tools/carbon_cover.py`
have identified all copies of each candidate. Each selected candidate contributes
its weight to `W` and its actual incidences to `f`. The scale `g` can be any
common divisor of the universe and candidate sizes. The indexed result applies
to the nonempty universe after any preprocessing.

The local socket lemma assumes three fixed socket pairs. These results do not
derive the full automorphism group of a carbon graph or verify the encoder.
-/

namespace TetraStereo.Combinatorics.CarbonParity

open ExactCoverParity

/-- Each inner vertex of a Cai–Fürer–Immerman gate is indexed by one even
triple. Swapping within fixed pairs preserves these triples exactly when
the third swap is the XOR of the first two. -/
theorem socket_swap_iff (a b c : Bool) :
    (∀ x y z : Bool, (x ^^ y ^^ z) = false ↔
      ((x ^^ a) ^^ (y ^^ b) ^^ (z ^^ c)) = false) ↔ c = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> decide

variable {X I : Type*}

/-- Only even quotients need an auxiliary site. -/
def extra (q t : ℕ) : ℕ := if q % 2 = 0 then t else 0

/-- The common coverage bit, the weight check, and the auxiliary bit.
Nonemptiness of the universe forces `t` to be a bit. -/
structure Checks (U : Finset X) (f : X → ℕ) (q W t y : ℕ) : Prop where
  common : ∀ u ∈ U, f u % 2 = t
  weight : W % 2 = (q * t) % 2
  pin : y = extra q t

variable {U : Finset X} {f : X → ℕ} {g q W t y : ℕ}

/-- The parity of the entire support reads out the common coverage bit. -/
theorem support_parity (nonempty : U.Nonempty) (checks : Checks U f q W t y) :
    (W + y) % 2 = t := by
  obtain ⟨u, hu⟩ := nonempty
  have common := checks.common u hu
  have weight := checks.weight
  rw [checks.pin, extra]
  rcases (show t = 0 ∨ t = 1 by omega) with e | e <;>
    simp only [e, Nat.mul_zero, Nat.mul_one] at weight ⊢ <;> split <;> omega

private theorem scale_pos (nonempty : U.Nonempty) (size : g * q = U.card) : 0 < g :=
  Nat.pos_of_mul_pos_right (size.symm ▸ Finset.card_pos.mpr nonempty : 0 < g * q)

private theorem covered (checks : Checks U f q W t y) (bit : t = 1) :
    ∀ u ∈ U, 1 ≤ f u := by
  intro u hu
  have := checks.common u hu
  omega

private theorem cover_weight (nonempty : U.Nonempty) (size : g * q = U.card)
    (total : g * W = ∑ u ∈ U, f u) (once : ∀ u ∈ U, f u = 1) : W = q := by
  apply Nat.mul_left_cancel (scale_pos nonempty size)
  rw [total, size, Finset.sum_congr rfl once]
  simp

/-- Odd support forces every item to occur at least once. -/
theorem odd_lower_bound (nonempty : U.Nonempty) (size : g * q = U.card)
    (total : g * W = ∑ u ∈ U, f u) (checks : Checks U f q W t y)
    (odd : (W + y) % 2 = 1) : t = 1 ∧ q + extra q 1 ≤ W + y := by
  have bit := (support_parity nonempty checks).symm.trans odd
  refine ⟨bit, ?_⟩
  rw [checks.pin, bit]
  apply Nat.add_le_add_right
  apply Nat.le_of_mul_le_mul_left _ (scale_pos nonempty size)
  rw [size, total]
  simpa using Finset.sum_le_sum (covered checks bit)

/-- At the odd threshold every item occurs exactly once, and conversely.
The total incidence and universe equations are explicit hypotheses. -/
theorem weighted_threshold_iff (nonempty : U.Nonempty) (size : g * q = U.card)
    (total : g * W = ∑ u ∈ U, f u) (checks : Checks U f q W t y) :
    ((W + y) % 2 = 1 ∧ W + y = q + extra q 1) ↔ ∀ u ∈ U, f u = 1 := by
  constructor
  · rintro ⟨odd, eq⟩
    have bit := (support_parity nonempty checks).symm.trans odd
    rw [checks.pin, bit] at eq
    apply (sum_eq_card_iff U f (covered checks bit)).mp
    rw [← total, Nat.add_right_cancel eq, size]
  · intro once
    have bit : t = 1 := by
      obtain ⟨u, hu⟩ := nonempty
      rw [← checks.common u hu, once u hu]
    rw [support_parity nonempty checks, checks.pin, bit, cover_weight nonempty size total once]
    exact ⟨rfl, rfl⟩

/-- A support satisfying all checks at the specified odd size. -/
def AtThreshold (U : Finset X) (f : X → ℕ) (q W : ℕ) : Prop :=
  ∃ t y, Checks U f q W t y ∧ (W + y) % 2 = 1 ∧ W + y = q + extra q 1

variable [DecidableEq X]

/-- Double-count the actual incidences to discharge the total hypothesis.
Each selected index has its own weight and must name a subset of the universe. -/
theorem indexed_threshold_iff (nonempty : U.Nonempty) (size : g * q = U.card)
    (sets : I → Finset X) (weight : I → ℕ) (s : Finset I)
    (inside : ∀ i ∈ s, sets i ⊆ U) (weights : ∀ i ∈ s, g * weight i = (sets i).card) :
    AtThreshold U (occurrences sets s) q (∑ i ∈ s, weight i) ↔ ExactCover U sets s := by
  have total : g * (∑ i ∈ s, weight i) = ∑ u ∈ U, occurrences sets s u := by
    rw [Finset.mul_sum, Finset.sum_congr rfl weights, ← cost_eq_sum U sets s inside]
    rfl
  constructor
  · rintro ⟨t, y, checks, odd, eq⟩
    have once := (weighted_threshold_iff nonempty size total checks).mp ⟨odd, eq⟩
    exact ⟨inside, fun u hu => (occurrences_eq_one_iff sets s u).mp (once u hu)⟩
  · intro cover
    have once : ∀ u ∈ U, occurrences sets s u = 1 :=
      fun u hu => (occurrences_eq_one_iff sets s u).mpr (cover.2 u hu)
    have eq := cover_weight nonempty size total once
    have checks : Checks U (occurrences sets s) q (∑ i ∈ s, weight i) 1 (extra q 1) := by
      refine ⟨fun u hu => ?_, by rw [eq, Nat.mul_one], rfl⟩
      rw [once u hu]
    exact ⟨_, _, checks, (weighted_threshold_iff nonempty size total checks).mpr once⟩

open scoped Classical in
/-- Counting by index retains distinct choices even for identical candidate sets. -/
theorem indexed_count (nonempty : U.Nonempty) (size : g * q = U.card)
    (sets : I → Finset X) (weight : I → ℕ) (pool : Finset I)
    (inside : ∀ i ∈ pool, sets i ⊆ U) (weights : ∀ i ∈ pool, g * weight i = (sets i).card) :
    (pool.powerset.filter (fun s =>
      AtThreshold U (occurrences sets s) q (∑ i ∈ s, weight i))).card =
      (pool.powerset.filter (ExactCover U sets)).card := by
  apply congrArg Finset.card
  ext s
  rw [Finset.mem_filter, Finset.mem_filter]
  apply and_congr_right
  intro hs
  have sub := Finset.mem_powerset.mp hs
  exact indexed_threshold_iff nonempty size sets weight s
    (fun i hi => inside i (sub hi)) (fun i hi => weights i (sub hi))

assert_kernel_only TetraStereo.Combinatorics.CarbonParity.socket_swap_iff
assert_kernel_only TetraStereo.Combinatorics.CarbonParity.support_parity
assert_kernel_only TetraStereo.Combinatorics.CarbonParity.odd_lower_bound
assert_kernel_only TetraStereo.Combinatorics.CarbonParity.weighted_threshold_iff
assert_kernel_only TetraStereo.Combinatorics.CarbonParity.indexed_threshold_iff
assert_kernel_only TetraStereo.Combinatorics.CarbonParity.indexed_count

end TetraStereo.Combinatorics.CarbonParity
