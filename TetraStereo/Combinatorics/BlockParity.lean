import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Data.Fintype.Card
import TetraStereo.KernelOnly

/-! # The first separating order under independent even flips inside blocks

A finite population indexes equally weighted samples, allowing repetitions.
Its entries may be signs in any characteristic-zero field. For cancellation
it suffices to reindex samples by each two-site flip in a single block.
No independence between the *block products* is required.

The support of a distinguishing product must be a union of whole blocks.
Projection takes the product in each block separately in each sample.
Thus projected moments retain the original multiplicities.
-/

namespace TetraStereo.Combinatorics.BlockParity

variable {I B Ω Ψ K : Type*} {r : ℕ} [Field K]

/-- Mean of a squarefree product on a finite support. -/
def mean [Fintype Ω] (X : Ω → I → K) (s : Finset I) : K :=
  (∑ w, ∏ p ∈ s, X w p) / (Fintype.card Ω : K)

/-- The two populations can have different numbers of samples. -/
def FirstSeparation [Fintype Ω] [Fintype Ψ] (X : Ω → I → K) (Y : Ψ → I → K) (d : ℕ) : Prop :=
  (∀ s : Finset I, s.card < d → mean X s = mean Y s) ∧
  ∃ s : Finset I, s.card = d ∧ mean X s ≠ mean Y s

/-- A permutation of samples realizes each specified pair flip and fixes
every other entry, including every other block. -/
def PairFlips (X : Ω → B × Fin r → K) : Prop :=
  ∀ (b : B) (i j : Fin r), i ≠ j → ∃ e : Equiv.Perm Ω, ∀ w,
    X (e w) (b, i) = -X w (b, i) ∧ X (e w) (b, j) = -X w (b, j) ∧
    ∀ p, p ≠ (b, i) → p ≠ (b, j) → X (e w) p = X w p

/-- One product per block, still indexed by the original samples. -/
def project (X : Ω → B × Fin r → K) (w : Ω) (b : B) : K :=
  ∏ i, X w (b, i)

/-- Selecting all sites in each of the selected blocks. -/
def expand (r : ℕ) (t : Finset B) : Finset (B × Fin r) :=
  t ×ˢ Finset.univ

theorem card_expand (r : ℕ) (t : Finset B) : (expand r t).card = r * t.card := by
  simp [expand, Nat.mul_comm]

/-- Permutations within blocks disappear. The induced sign on the moving
block is the product of the individual transport signs. -/
theorem project_transport (X phase : Ω → B × Fin r → K)
    (g : Ω → Equiv.Perm B) (σ : Ω → B → Equiv.Perm (Fin r)) (w : Ω) (b : B) :
    project (fun a p => phase a p * X a (g a p.1, σ a p.1 p.2)) w b =
      project phase w b * project X w (g w b) := by
  unfold project
  rw [Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Fintype.prod_equiv (σ w b) _ _ fun _ => rfl)

/-- A global mirror changes each block product exactly by the size parity. -/
theorem project_mirror (X : Ω → B × Fin r → K) (w : Ω) (b : B) :
    project (fun a p => -X a p) w b = (-1 : K) ^ r * project X w b := by
  simp only [project, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

variable [Fintype Ω] [Fintype Ψ] {X : Ω → B × Fin r → K} {Y : Ψ → B × Fin r → K}

/-- Reassemble a moment from its complete blocks. -/
theorem mean_expand (X : Ω → B × Fin r → K) (t : Finset B) :
    mean X (expand r t) = mean (project X) t := by
  simp only [mean, expand, Finset.prod_product, project]

private theorem whole_or_partial (s : Finset (B × Fin r)) :
    (∃ t, s = expand r t) ∨ ∃ b i j, (b, i) ∈ s ∧ (b, j) ∉ s := by
  classical
  by_cases h : ∃ b i j, (b, i) ∈ s ∧ (b, j) ∉ s
  · exact .inr h
  left
  refine ⟨s.image Prod.fst, ?_⟩
  ext ⟨b, j⟩
  rw [expand, Finset.mem_product, Finset.mem_image]
  constructor
  · exact fun hj => ⟨⟨(b, j), hj, rfl⟩, Finset.mem_univ _⟩
  · rintro ⟨⟨⟨a, i⟩, hi, e⟩, _⟩
    change a = b at e
    subst a
    exact Classical.byContradiction fun hj => h ⟨b, i, j, hi, hj⟩

variable [CharZero K]

/-- A pair straddling the support reverses every summand under a bijection. -/
theorem mean_partial (flip : PairFlips X) (s : Finset (B × Fin r))
    {b : B} {i j : Fin r} (hi : (b, i) ∈ s) (hj : (b, j) ∉ s) : mean X s = 0 := by
  classical
  obtain ⟨e, he⟩ := flip b i j (fun eq => hj (eq ▸ hi))
  let f (w : Ω) := ∏ p ∈ s, X w p
  have rev (w : Ω) : f (e w) = -f w := by
    have fix : ∏ p ∈ s.erase (b, i), X (e w) p = ∏ p ∈ s.erase (b, i), X w p := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      exact (he w).2.2 p hne (fun eq => hj (eq ▸ hmem))
    unfold f
    rw [← Finset.mul_prod_erase s (X (e w)) hi, ← Finset.mul_prod_erase s (X w) hi,
      fix, (he w).1, neg_mul]
  have cancel : -(∑ w, f w) = ∑ w, f w := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv e _ _ fun w => (rev w).symm
  change (∑ w, f w) / _ = 0
  rw [CharZero.neg_eq_self_iff.mp cancel, zero_div]

/-- Exact correspondence for all distinguishing supports, at every order. -/
theorem separates_iff (fx : PairFlips X) (fy : PairFlips Y) (s : Finset (B × Fin r)) :
    mean X s ≠ mean Y s ↔
      ∃ t, s = expand r t ∧ mean (project X) t ≠ mean (project Y) t := by
  constructor
  · intro sep
    rcases whole_or_partial s with ⟨t, rfl⟩ | ⟨b, i, j, hi, hj⟩
    · exact ⟨t, rfl, by simpa only [mean_expand] using sep⟩
    · exact (sep ((mean_partial fx s hi hj).trans (mean_partial fy s hi hj).symm)).elim
  · rintro ⟨t, rfl, sep⟩
    simpa only [mean_expand] using sep

/-- A least distinguishing support of size d on block products lifts to
a least distinguishing support of size r times d on individual sites. -/
theorem lift_first (fx : PairFlips X) (fy : PairFlips Y) {d : ℕ}
    (h : FirstSeparation (project X) (project Y) d) : FirstSeparation X Y (r * d) := by
  obtain ⟨agree, t, size, sep⟩ := h
  constructor
  · intro s small
    by_contra diff
    obtain ⟨u, rfl, ne⟩ := (separates_iff fx fy s).mp diff
    rw [card_expand] at small
    exact ne (agree u (Nat.lt_of_mul_lt_mul_left small))
  · exact ⟨expand r t, by rw [card_expand, size], (separates_iff fx fy _).mpr ⟨t, rfl, sep⟩⟩

/-- For positive block size this gives all possible first orders, including
the converse divisibility restriction. -/
theorem first_iff (hr : 0 < r) (fx : PairFlips X) (fy : PairFlips Y) (k : ℕ) :
    FirstSeparation X Y k ↔
      ∃ d, k = r * d ∧ FirstSeparation (project X) (project Y) d := by
  constructor
  · rintro ⟨agree, s, size, sep⟩
    obtain ⟨t, rfl, ne⟩ := (separates_iff fx fy s).mp sep
    rw [card_expand] at size
    refine ⟨t.card, size.symm, ?_, t, rfl, ne⟩
    intro u small
    have h : (expand r u).card < k := by
      rw [card_expand, ← size]
      exact Nat.mul_lt_mul_of_pos_left small hr
    simpa only [mean_expand] using agree _ h
  · rintro ⟨d, rfl, h⟩
    exact lift_first fx fy h

assert_kernel_only TetraStereo.Combinatorics.BlockParity.card_expand
assert_kernel_only TetraStereo.Combinatorics.BlockParity.project_transport
assert_kernel_only TetraStereo.Combinatorics.BlockParity.project_mirror
assert_kernel_only TetraStereo.Combinatorics.BlockParity.mean_expand
assert_kernel_only TetraStereo.Combinatorics.BlockParity.mean_partial
assert_kernel_only TetraStereo.Combinatorics.BlockParity.separates_iff
assert_kernel_only TetraStereo.Combinatorics.BlockParity.lift_first
assert_kernel_only TetraStereo.Combinatorics.BlockParity.first_iff

end TetraStereo.Combinatorics.BlockParity
