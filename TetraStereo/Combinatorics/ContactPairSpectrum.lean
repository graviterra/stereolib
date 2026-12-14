import TetraStereo.Combinatorics.ContactPuncturedProduct
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Antipodal differences and neighbor collisions in a binary cube

All Walsh transforms and squared norms use integer counting measure.
On a cube whose dimension is divisible by four, adjacency expands
the squared norm of a complement-odd function by at least four.
-/

namespace TetraStereo.Combinatorics.ContactPairSpectrum

open Finset
open ContactPuncturedProduct (Cube chi phase chi_add chi_sum orthogonal)
open scoped Classical
noncomputable section

variable {A C : Type*}

/-- The single-coordinate change at `i`. -/
def bit (i : A) : Cube A := fun j => if i = j then 1 else 0

private theorem twice (x : Cube A) : x + x = 0 := by
  funext i
  exact (show ∀ z : ZMod 2, z + z = 0 by decide) _

variable [Fintype A]

def walsh (f : Cube A → ℤ) (b : Cube A) : ℤ := ∑ x, f x * chi b x

def adjacency (f : Cube A → ℤ) (x : Cube A) : ℤ := ∑ i, f (x + bit i)

def energy (f : Cube A → ℤ) : ℤ := ∑ x, f x ^ 2

/-- Parseval with unnormalized coefficients and integer weights. -/
theorem parseval (f : Cube A → ℤ) :
    energy (walsh f) = energy f * Fintype.card (Cube A) := by
  have inversion (x : Cube A) :
      (∑ b, walsh f b * chi b x) = f x * Fintype.card (Cube A) := by
    simp only [walsh, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, orthogonal]
    simp [mul_ite]
  have expand (b : Cube A) :
      walsh f b ^ 2 = ∑ x, f x * (walsh f b * chi b x) := by
    rw [sq]
    conv_lhs => rhs; unfold walsh
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  simp only [energy, expand]
  rw [sum_comm]
  simp_rw [← mul_sum, inversion, ← mul_assoc, ← sq, ← sum_mul]

private theorem translate (f : Cube A → ℤ) (u b : Cube A) :
    walsh (fun x => f (x + u)) b = walsh f b * chi b u := by
  calc
    _ = ∑ x, f x * chi b (x + u) := by
      apply Fintype.sum_equiv (Equiv.addRight u)
      intro x
      simp [add_assoc, twice]
    _ = _ := by simp only [walsh, sum_mul, chi_add, mul_assoc]

theorem walsh_adjacency (f : Cube A → ℤ) (b : Cube A) :
    walsh (adjacency f) b = walsh f b * ∑ i : A, chi b (bit i) := by
  rw [mul_sum]
  conv_lhs =>
    unfold walsh adjacency
    simp only [sum_mul]
    rw [sum_comm]
  exact sum_congr rfl (fun i _ => translate f (bit i) b)

omit [Fintype A] in
/-- The sum of signs equals the number of terms plus their product
minus one, modulo four. -/
private theorem sign_sum (s : Finset A) (v : A → ℤ)
    (sign : ∀ i, v i = 1 ∨ v i = -1) :
    ((∏ i ∈ s, v i) = 1 ∨ (∏ i ∈ s, v i) = -1) ∧
    ∃ z : ℤ, (∑ i ∈ s, v i) = s.card + (∏ i ∈ s, v i) - 1 + 4 * z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Or.inl (by simp), 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨hs, z, hz⟩ := ih
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi]
    rcases sign i with hp | hn
    · rw [hp, one_mul]
      exact ⟨hs, z, by omega⟩
    · rw [hn, neg_one_mul]
      rcases hs with h | h
      · exact ⟨Or.inr (by omega), z, by omega⟩
      · exact ⟨Or.inl (by omega), z - 1, by omega⟩

private theorem odd_weight_gap (b : Cube A) (four : 4 ∣ Fintype.card A)
    (odd : chi b 1 = -1) : 4 ≤ (∑ i : A, chi b (bit i)) ^ 2 := by
  have total : (∑ i : A, bit i) = (1 : Cube A) := by
    funext j
    simp [sum_apply, bit]
  have signs (i : A) : chi b (bit i) = 1 ∨ chi b (bit i) = -1 := by
    unfold chi phase
    split <;> simp
  obtain ⟨z, hz⟩ := (sign_sum univ (fun i : A => chi b (bit i)) signs).2
  rw [card_univ, ← chi_sum, total, odd] at hz
  obtain ⟨n, hn⟩ := four
  have gap : (∑ i : A, chi b (bit i)) ≤ -2 ∨ 2 ≤ (∑ i : A, chi b (bit i)) := by
    omega
  rcases gap with h | h <;> nlinarith

/-- Complement-odd functions have no coefficients at even weights.
The odd Walsh eigenvalues of cube adjacency have magnitude at least two. -/
theorem adjacency_energy (f : Cube A → ℤ) (four : 4 ∣ Fintype.card A)
    (anti : ∀ x, f (x + 1) = -f x) :
    4 * energy f ≤ energy (adjacency f) := by
  have each (b : Cube A) : 4 * walsh f b ^ 2 ≤ walsh (adjacency f) b ^ 2 := by
    rw [walsh_adjacency, mul_pow, mul_comm 4]
    by_cases h : chi b 1 = -1
    · exact mul_le_mul_of_nonneg_left (odd_weight_gap b four h) (sq_nonneg _)
    have one : chi b 1 = 1 := by
      unfold chi phase at h ⊢
      split <;> simp_all
    have z := translate f 1 b
    simp only [walsh, anti, one, mul_one, neg_mul, sum_neg_distrib] at z
    have zero : walsh f b = 0 := by unfold walsh; omega
    simp [zero]
  have bound : 4 * energy (walsh f) ≤ energy (walsh (adjacency f)) := by
    unfold energy
    rw [mul_sum]
    exact sum_le_sum (fun b _ => each b)
  rw [parseval, parseval, ← mul_assoc] at bound
  exact le_of_mul_le_mul_right bound (Nat.cast_pos.mpr Fintype.card_pos)

def evenWord (x : Cube A) : Prop := (∑ i, x i) = 0

private theorem even_bit (x : Cube A) (i : A) :
    evenWord (x + bit i) ↔ ¬ evenWord x := by
  have bitSum : (∑ j, bit i j) = 1 := by simp [bit]
  simp only [evenWord, Pi.add_apply, sum_add_distrib, bitSum]
  exact (show ∀ z : ZMod 2, z + 1 = 0 ↔ ¬z = 0 by decide) _

private theorem even_complement (four : 4 ∣ Fintype.card A) (x : Cube A) :
    evenWord (x + 1) ↔ evenWord x := by
  obtain ⟨n, hn⟩ := four
  simp only [evenWord, Pi.add_apply, sum_add_distrib, Pi.one_apply, sum_const,
    card_univ, nsmul_eq_mul, mul_one, hn, Nat.cast_mul,
    show ((4 : ℕ) : ZMod 2) = 0 by decide, zero_mul, add_zero]

private def unitColor (v c : C) : ℤ := if c = v then 1 else 0

variable (h : Cube A → C)

/-- Multiplicity of a color among the one-bit neighbors. -/
def multiplicity (c : C) (x : Cube A) : ℤ := ∑ i, unitColor (h (x + bit i)) c

theorem multiplicity_card (c : C) (x : Cube A) :
    multiplicity h c x =
      ((univ.filter fun i => h (x + bit i) = c).card : ℤ) := by
  simp [multiplicity, unitColor, eq_comm]

/-- Even words at which the two opposite colors differ, counting both orientations. -/
def disagreements : ℕ :=
  (univ.filter fun x => evenWord x ∧ h x ≠ h (x + 1)).card

private def contrast (c : C) (x : Cube A) : ℤ :=
  if evenWord x then unitColor (h x) c - unitColor (h (x + 1)) c else 0

private def centered (c : C) (x : Cube A) : ℤ :=
  if evenWord x then 0 else multiplicity h c x - 1

private theorem contrast_anti (four : 4 ∣ Fintype.card A) (c : C) (x : Cube A) :
    contrast h c (x + 1) = -contrast h c x := by
  simp only [contrast, even_complement four, add_assoc, twice, add_zero]
  split <;> ring

private theorem adjacency_contrast (four : 4 ∣ Fintype.card A) (c : C) (y : Cube A) :
    adjacency (contrast h c) y = centered h c y - centered h c (y + 1) := by
  have move (i : A) : y + bit i + 1 = y + 1 + bit i := add_right_comm _ _ _
  simp only [adjacency, contrast, even_bit, centered, even_complement four, move]
  by_cases hy : evenWord y
  · simp [hy]
  · simp only [hy, not_false_eq_true, if_true, if_false, sum_sub_distrib, multiplicity]
    ring

private theorem contrast_bound (four : 4 ∣ Fintype.card A) (c : C) :
    energy (contrast h c) ≤ energy (centered h c) := by
  have shift : (∑ y : Cube A, centered h c (y + 1) ^ 2) = energy (centered h c) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Cube A)) _ (fun y => centered h c y ^ 2)
      fun _ => rfl
  have upper : energy (adjacency (contrast h c)) ≤ 4 * energy (centered h c) := by
    calc
      _ ≤ ∑ y, (2 * centered h c y ^ 2 + 2 * centered h c (y + 1) ^ 2) := by
        apply sum_le_sum
        intro y _
        rw [adjacency_contrast h four]
        linarith [sq_nonneg (centered h c y + centered h c (y + 1))]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, shift]
        unfold energy
        ring
  have lower := adjacency_energy (contrast h c) four (contrast_anti h four c)
  omega

variable [Fintype C]

/-- Ordered pairs of distinct neighbors having the same color at an
odd center.  Even centers are excluded. -/
def orderedCollisions (y : Cube A) : ℤ :=
  if evenWord y then 0
  else ∑ c, multiplicity h c y * (multiplicity h c y - 1)

private theorem contrast_row (x : Cube A) :
    (∑ c, contrast h c x ^ 2) =
      if evenWord x ∧ h x ≠ h (x + 1) then 2 else 0 := by
  have dot (v w : C) :
      (∑ c, unitColor v c * unitColor w c) = if v = w then 1 else 0 := by
    simp [unitColor, eq_comm]
  have expand (a b : ℤ) : (a - b) ^ 2 = a*a + b*b - 2 * (a*b) := by ring
  by_cases he : evenWord x
  · simp only [contrast, he, if_true, true_and, expand, sum_sub_distrib,
      sum_add_distrib, ← mul_sum, dot]
    by_cases eq : h x = h (x + 1) <;> simp [eq]
  · simp [contrast, he]

private theorem centered_row (colors : Fintype.card C = Fintype.card A) (y : Cube A) :
    (∑ c, centered h c y ^ 2) = orderedCollisions h y := by
  have mass : (∑ c, multiplicity h c y) = (Fintype.card C : ℤ) := by
    unfold multiplicity
    rw [sum_comm]
    simp [unitColor, colors]
  have expand (z : ℤ) : (z - 1) ^ 2 = z * (z - 1) - z + 1 := by ring
  by_cases he : evenWord y
  · simp [centered, orderedCollisions, he]
  · simp only [centered, orderedCollisions, he, if_false, expand,
      sum_add_distrib, sum_sub_distrib, mass, sum_const, card_univ, nsmul_eq_mul, mul_one]
    ring

/-- The total collision count on the odd side bounds twice the number
of even words at which the coloring differs from its opposite.  The
values of the coloring on odd inputs play no role. -/
theorem spectral_collision (four : 4 ∣ Fintype.card A)
    (colors : Fintype.card C = Fintype.card A) :
    2 * (disagreements h : ℤ) ≤ ∑ y, orderedCollisions h y := by
  calc
    _ = ∑ c, energy (contrast h c) := by
      unfold energy
      rw [sum_comm]
      simp_rw [contrast_row]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl
    _ ≤ ∑ c, energy (centered h c) := sum_le_sum (fun c _ => contrast_bound h four c)
    _ = _ := by
      unfold energy
      rw [sum_comm]
      exact sum_congr rfl (fun y _ => centered_row h colors y)

/-- Even words at which the opposite colors agree, including the two
representatives of the empty class when the original pair agrees. -/
def agreements : ℕ :=
  (univ.filter fun x => evenWord x ∧ h x = h (x + 1)).card

omit [Fintype C] in
private theorem even_count {d : ℕ} (dim : Fintype.card A = d + 2) :
    disagreements h + agreements h = 2 * 2 ^ d := by
  have pos : 0 < Fintype.card A := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  let E (x : Cube A) : ℕ := if evenWord x then 1 else 0
  have shift : (∑ x, E (x + bit i)) = ∑ x, E x :=
    Fintype.sum_equiv (Equiv.addRight (bit i)) _ E (fun _ => rfl)
  have equal (x : Cube A) : E x + E (x + bit i) = 1 := by
    by_cases hx : evenWord x <;> simp [E, even_bit, hx]
  have total : (∑ x, E x) + (∑ x, E x) = 2 ^ (d + 2) := by
    conv_lhs => rhs; rw [← shift]
    rw [← sum_add_distrib]
    simp [equal, Cube, ZMod.card, dim]
  have count (p : Cube A → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ x, if p x then 1 else 0 := by
    rw [← sum_filter]
    simp
  have split : disagreements h + agreements h = ∑ x, E x := by
    unfold disagreements agreements
    rw [count, count, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : h x = h (x + 1) <;> simp [E, hx]
  rw [pow_add] at total
  omega

/-- The witness inequality.  The two counting hypotheses identify the
agreement words with the two representatives of each witness class
(including the empty class), and the ordered neighbor collisions with
four occurrences per incoming witness (two centers and two orders). -/
theorem witness_bound {d own incoming : ℕ} (dim : Fintype.card A = d + 2)
    (four : 4 ∣ Fintype.card A) (colors : Fintype.card C = Fintype.card A)
    (pairs : agreements h = 2 * (own + 1))
    (count : (∑ y, orderedCollisions h y) = 4 * (incoming : ℤ)) :
    2 ^ d ≤ own + 1 + incoming := by
  have sides := even_count h dim
  have bound := spectral_collision h four colors
  omega

/-- Vanishing total collision count forces each color to occur exactly
once in each odd neighborhood. -/
theorem complete_palette (colors : Fintype.card C = Fintype.card A)
    (zero : (∑ y, orderedCollisions h y) = 0) (y : Cube A) (hy : ¬ evenWord y) (c : C) :
    (univ.filter fun i => h (y + bit i) = c).card = 1 := by
  have nonneg (x : Cube A) : 0 ≤ orderedCollisions h x := by
    rw [← centered_row h colors]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  have here := (sum_eq_zero_iff_of_nonneg (fun x _ => nonneg x)).mp zero y (mem_univ _)
  rw [← centered_row h colors] at here
  have term := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp here c (mem_univ _)
  rw [sq_eq_zero_iff, centered, if_neg hy, multiplicity_card] at term
  omega

/-- A family on which a binary additive test is one occupies at most
half the ambient finite group.  A translate by any member is disjoint. -/
theorem half_bound {V : Type*} [Fintype V] [AddGroup V] (test : V →+ ZMod 2)
    (s : Finset V) (hit : ∀ v ∈ s, test v = 1) :
    2 * s.card ≤ Fintype.card V := by
  rcases s.eq_empty_or_nonempty with h0 | ⟨w, hw⟩
  · simp [h0]
  let shift : V → V := fun v => v + w
  have inj : Function.Injective shift := fun _ _ heq => add_right_cancel heq
  have disj : Disjoint s (s.image shift) := by
    rw [disjoint_left]
    intro x hx hshift
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hshift
    have hone := hit _ hx
    rw [show shift v = v + w from rfl, map_add, hit _ hv, hit _ hw] at hone
    exact (show (1 : ZMod 2) + 1 ≠ 1 by decide) hone
  have size := card_le_univ (s ∪ s.image shift)
  rw [card_union_of_disjoint disj, card_image_of_injective _ inj, ← two_mul] at size
  exact size

/-- A maximal span of rank r in ambient dimension d saturates.  The
incoming directions inject into the nonzero points of a space of size
2^(d-r).  Twice the incoming mass is bounded by 2^r per direction.
The doubled form covers r=0 without any division. -/
theorem span_saturation {d r own incoming directions : ℕ}
    (rank : r ≤ d) (space : own + 1 ≤ 2 ^ r)
    (arrows : directions + 1 ≤ 2 ^ (d - r))
    (mass : 2 * incoming ≤ directions * 2 ^ r)
    (lower : 2 ^ d ≤ own + 1 + incoming) :
    r = d ∧ own + 1 = 2 ^ d ∧ incoming = 0 ∧ directions = 0 := by
  have capacity := Nat.mul_le_mul_right (2 ^ r) arrows
  rw [← pow_add, Nat.sub_add_cancel rank, add_mul, one_mul] at capacity
  have le : 2 ^ d ≤ 2 ^ r := by omega
  have same : r = d :=
    rank.antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  subst r
  rw [Nat.sub_self, pow_zero] at arrows
  omega

variable {Q P : Type*} [Fintype Q] [Fintype P] [Zero P]
  {V : Q → Type*} [∀ q, Fintype (V q)] [∀ q, AddGroup (V q)]

/-- Spectral saturation for a chosen pair.  The parameters describe
its own witness count, the distinct nonzero points in its annihilator
representing incoming directions, and the witnessing sets on the
incoming spans.  Each such set passes a binary additive splitting test.
Only these finite incidence hypotheses and the two cube counts are
needed; the construction of the pair data is separate. -/
theorem maximal_span {d r own : ℕ} (dim : Fintype.card A = d + 2)
    (four : 4 ∣ Fintype.card A) (colors : Fintype.card C = Fintype.card A)
    (pairs : agreements h = 2 * (own + 1)) (space : own + 1 ≤ 2 ^ r)
    (rank : r ≤ d) (annihilator : Fintype.card P = 2 ^ (d - r))
    (label : Q → P) (inj : Function.Injective label) (nz : ∀ q, label q ≠ 0)
    (largest : ∀ q, Fintype.card (V q) ≤ 2 ^ r)
    (test : ∀ q, V q →+ ZMod 2) (witness : ∀ q, Finset (V q))
    (hit : ∀ q, ∀ v ∈ witness q, test q v = 1)
    (count : (∑ y, orderedCollisions h y) = 4 * ((∑ q, (witness q).card : ℕ) : ℤ)) :
    r = d ∧ own + 1 = 2 ^ d ∧ Fintype.card Q = 0 ∧
      (∀ x, evenWord x → h x = h (x + 1)) ∧
      (∀ y, ¬ evenWord y → ∀ c, (univ.filter fun i => h (y + bit i) = c).card = 1) := by
  have sub : univ.image label ⊆ univ.erase 0 := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨nz q, mem_univ _⟩
  have arrows : Fintype.card Q + 1 ≤ 2 ^ (d - r) := by
    have size := card_le_card sub
    rw [card_image_of_injective _ inj, card_erase_of_mem (mem_univ _),
      card_univ, card_univ] at size
    have pos : 0 < Fintype.card P := Fintype.card_pos
    omega
  have mass : 2 * (∑ q, (witness q).card) ≤ Fintype.card Q * 2 ^ r := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _q : Q, 2 ^ r :=
        sum_le_sum (fun q _ => (half_bound (test q) _ (hit q)).trans (largest q))
      _ = _ := by simp
  have lower := witness_bound h dim four colors pairs count
  obtain ⟨same, full, noMass, none⟩ := span_saturation rank space arrows mass lower
  have zero : (∑ y, orderedCollisions h y) = 0 := by omega
  refine ⟨same, full, none, ?_, complete_palette h colors zero⟩
  have total := even_count h dim
  have empty : disagreements h = 0 := by omega
  unfold disagreements at empty
  rw [card_eq_zero] at empty
  intro x hx
  by_contra ne
  have member : x ∈ univ.filter (fun y => evenWord y ∧ h y ≠ h (y + 1)) :=
    mem_filter.mpr ⟨mem_univ x, hx, ne⟩
  rw [empty] at member
  exact notMem_empty x member

end
end TetraStereo.Combinatorics.ContactPairSpectrum

assert_kernel_only TetraStereo.Combinatorics.ContactPairSpectrum.parseval
assert_kernel_only TetraStereo.Combinatorics.ContactPairSpectrum.walsh_adjacency
assert_kernel_only TetraStereo.Combinatorics.ContactPairSpectrum.adjacency_energy
assert_kernel_only TetraStereo.Combinatorics.ContactPairSpectrum.multiplicity_card
assert_kernel_only TetraStereo.Combinatorics.ContactPairSpectrum.spectral_collision
assert_kernel_only TetraStereo.Combinatorics.ContactPairSpectrum.witness_bound
assert_kernel_only TetraStereo.Combinatorics.ContactPairSpectrum.complete_palette
assert_kernel_only TetraStereo.Combinatorics.ContactPairSpectrum.half_bound
assert_kernel_only TetraStereo.Combinatorics.ContactPairSpectrum.span_saturation
assert_kernel_only TetraStereo.Combinatorics.ContactPairSpectrum.maximal_span
