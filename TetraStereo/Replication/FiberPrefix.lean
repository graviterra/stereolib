import TetraStereo.Replication.FiberDual
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# An exact cost-dependent allowance for finite hiding

If every affordable word is blocked, a common mixture suffices after
crediting each rival for its own sum of positive deficits. The divisor
is the first excluded integer cost. Two probes show that it is sharp.
-/

noncomputable section
namespace Replication.Fiber
open Finset

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

/-- Word cost is integral. The empty word is harmless. -/
def Hidden (f : I → J → ℝ) (y : J → ℝ) (t : J → ℕ) (N : ℕ) : Prop :=
  ∀ b : J → ℕ, ∑ j, t j * b j ≤ N →
    ∃ i, value (fun j => (b j : ℝ)) y ≤ value (fun j => (b j : ℝ)) (f i)

/-- Round each positive entry strictly down, even at an integer. -/
lemma under {x : ℝ} (hx : 0 ≤ x) :
    let b := (⌈x⌉₊ - 1 : ℕ)
    (b : ℝ) ≤ x ∧ x ≤ (b : ℝ) + 1 ∧ (0 < x → (b : ℝ) < x) := by
  dsimp only
  rcases hx.eq_or_lt with h|h
  · subst x
    simp
  have h1 := Nat.one_le_ceil_iff.mpr h
  have h2 : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := Nat.lt_ceil.mp (by omega)
  refine ⟨h2.le, ?_, fun _ => h2⟩
  rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
  exact Nat.le_ceil _

lemma round_cost {t : J → ℕ} {N : ℕ} {a : J → ℝ}
    (ht : ∀ j, 0 < t j) (ha : 0 ≤ a)
    (total : ∑ j, (t j : ℝ) * a j = N + 1) :
    ∃ b : J → ℕ, ∑ j, t j * b j ≤ N ∧
      ∀ j, (b j : ℝ) ≤ a j ∧ a j ≤ (b j : ℝ) + 1 := by
  let b : J → ℕ := fun j => ⌈a j⌉₊ - 1
  refine ⟨b, ?_, fun j => ⟨(under (ha j)).1, (under (ha j)).2.1⟩⟩
  have hpos : ∃ j, 0 < a j := by
    by_contra! h
    have hzero : ∀ j, a j = 0 := fun j => le_antisymm (h j) (ha j)
    simp [hzero] at total
    linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨k, hk⟩ := hpos
  have hlt : ∑ j, (t j : ℝ) * (b j : ℝ) < ∑ j, (t j : ℝ) * a j :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (under (ha j)).1
      (Nat.cast_nonneg _))
      ⟨k, mem_univ k, mul_lt_mul_of_pos_left ((under (ha k)).2.2 hk)
        (Nat.cast_pos.mpr (ht k))⟩
  rw [total] at hlt
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

def deficit (y z : J → ℝ) : ℝ := ∑ j, max (y j - z j) 0

def credit (f : I → J → ℝ) (y : J → ℝ) (t : J → ℕ) (N : ℕ) (i : I) (j : J) : ℝ :=
  f i j + t j * (deficit y (f i) / (N + 1))

lemma residual {a b y z : J → ℝ} (h : ∀ j, b j ≤ a j ∧ a j ≤ b j + 1)
    (hword : value b y ≤ value b z) :
    value a y ≤ value a z + deficit y z := by
  have bound : ∑ j, (a j - b j) * (y j - z j) ≤ deficit y z := by
    apply sum_le_sum
    intro j _
    rcases h j with ⟨h1, h2⟩
    rcases le_total (y j - z j) 0 with he|he
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) he).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left he (by linarith)).trans (le_max_left _ _)
  simp only [sub_mul, mul_sub, sum_sub_distrib] at bound
  unfold value at *
  linarith

omit [Fintype I] [Nonempty I] in
lemma value_credit (f : I → J → ℝ) (y : J → ℝ) (t : J → ℕ) (N : ℕ) (i : I)
    {a : J → ℝ} (total : ∑ j, (t j : ℝ) * a j = N + 1) :
    value a (credit f y t N i) = value a (f i) + deficit y (f i) := by
  have hne : (N : ℝ) + 1 ≠ 0 := by positivity
  simp only [value, credit, mul_add, sum_add_distrib, ← mul_assoc]
  simp_rw [mul_comm (a _) ((t _) : ℝ), ← sum_mul, total, mul_div_cancel₀ _ hne]

lemma value_scale (c : J → ℝ) (s : ℝ) (z : J → ℝ) :
    value (fun j => s * c j) z = s * value c z := by
  simp [value, mul_assoc, mul_sum]

/-- One mixture suffices after the rival-specific allowances.
Neither the number of tests nor the number of rivals enters the divisor. -/
theorem credit_mixture {f : I → J → ℝ} {y : J → ℝ} {t : J → ℕ} {N : ℕ}
    (ht : ∀ j, 0 < t j) (hidden : Hidden f y t N) :
    ∃ p ∈ stdSimplex ℝ I, y ≤ mean (credit f y t N) p := by
  apply (support_iff _ _).mpr
  intro c hc
  by_cases hp : ∃ j, 0 < c j
  · obtain ⟨k, hk⟩ := hp
    let S := ∑ j, (t j : ℝ) * c j
    have hS : 0 < S := sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hc j))
      ⟨k, mem_univ k, mul_pos (Nat.cast_pos.mpr (ht k)) hk⟩
    let s := ((N : ℝ) + 1) / S
    let a := fun j => s * c j
    have hs : 0 < s := div_pos (by positivity) hS
    have ha : 0 ≤ a := fun j => mul_nonneg hs.le (hc j)
    have total : ∑ j, (t j : ℝ) * a j = N + 1 := by
      unfold a
      simp_rw [mul_left_comm (↑(t _)) s _, ← mul_sum]
      exact div_mul_cancel₀ _ hS.ne'
    obtain ⟨b, hb, hround⟩ := round_cost ht ha total
    obtain ⟨i, hi⟩ := hidden b hb
    apply le_trans _ (value_le _ _ i)
    apply le_of_mul_le_mul_left _ hs
    rw [← value_scale, ← value_scale, value_credit _ _ _ _ _ total]
    exact residual hround hi
  · push Not at hp
    have hzero : ∀ j, c j = 0 := fun j => le_antisymm (hp j) (hc j)
    obtain ⟨i⟩ := ‹Nonempty I›
    apply le_trans _ (value_le _ _ i)
    simp [value, hzero]

/-- A common upper bound on the deficits gives a fixed target shift. -/
theorem allowance {f : I → J → ℝ} {y : J → ℝ} {t : J → ℕ} {N : ℕ} {B : ℝ}
    (ht : ∀ j, 0 < t j) (hidden : Hidden f y t N)
    (hB : ∀ i, deficit y (f i) ≤ B) :
    ∃ p ∈ stdSimplex ℝ I, (fun j => y j - t j * (B / (N + 1))) ≤ mean f p := by
  obtain ⟨p, hp, h⟩ := credit_mixture ht hidden
  refine ⟨p, hp, fun j => sub_le_iff_le_add.mpr ((h j).trans ?_)⟩
  calc
    _ ≤ ∑ i, p i * (f i j + t j * (B / (N + 1))) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hB i) (by positivity))
          (Nat.cast_nonneg _))) (hp.1 i)
    _ = _ := by simp only [mean, mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul]

/-- Observations at nonnegative count vectors of unbounded length test
exactly the ordinary common-mixture condition. -/
theorem words_iff {f : I → J → ℝ} {y : J → ℝ} :
    (∃ p ∈ stdSimplex ℝ I, y ≤ mean f p) ↔
      ∀ b : J → ℕ, value (fun j => b j) y ≤ height f (fun j => b j) := by
  rw [support_iff]
  constructor
  · exact fun h b => h (fun j => b j) (fun j => Nat.cast_nonneg _)
  intro h c hc
  by_contra! hfail
  let B := univ.sup' univ_nonempty fun i => deficit y (f i)
  have hB (i : I) : deficit y (f i) ≤ B :=
    le_sup' (fun k => deficit y (f k)) (mem_univ i)
  let gap := value c y - height f c
  have hg : 0 < gap := sub_pos.mpr hfail
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ j, c j) * B / gap)
  have hid : Hidden f y (fun _ => 1) N := by
    intro b _
    obtain ⟨i, hi⟩ := witness f (fun j => b j)
    exact ⟨i, (h b).trans_eq hi⟩
  obtain ⟨p, hp, hh⟩ := allowance (fun _ => Nat.zero_lt_one) hid hB
  have hold := (support_iff f _).mp ⟨p, hp, hh⟩ c hc
  have eq : value c (fun j => y j - ((1 : ℕ) : ℝ) * (B / (N + 1))) =
      value c y - (∑ j, c j) * B / (N + 1) := by
    simp only [value, Nat.cast_one, one_mul, mul_sub, sum_sub_distrib, ← sum_mul,
      mul_div_assoc]
  rw [eq] at hold
  have lt : (∑ j, c j) * B / (N + 1) < gap := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [(div_lt_iff₀ hg).mp hN]
  unfold gap at lt
  linarith

variable {E : Type*} [Fintype E] [Nonempty E] (d : Moves I E)

/-- A robust certificate from integer words alone. -/
theorem Moves.robust_words {f : I → J → ℝ} {y : J → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    (∃ p, d.Safe f y r p) ↔
      r * d.mass ≤ 1 ∧ ∀ b : J → ℕ,
        value (fun j => b j) y + r * d.cost f (fun j => b j) ≤ height f (fun j => b j) := by
  rw [d.robust_iff f hr, words_iff]
  exact and_congr_right fun cap => by simp_rw [d.height_table f cap, le_sub_iff_add_le]

/-- Finite observations of the reduced table protect a shifted target. -/
theorem Moves.robust_prefix {f : I → J → ℝ} {y : J → ℝ} {t : J → ℕ}
    {N : ℕ} {B r : ℝ} (hr : 0 ≤ r) (cap : r * d.mass ≤ 1)
    (ht : ∀ j, 0 < t j) (hidden : Hidden (d.table f r) y t N)
    (hB : ∀ i, deficit y (d.table f r i) ≤ B) :
    ∃ p, d.Safe f (fun j => y j - t j * (B / (N + 1))) r p :=
  (d.robust_iff f hr).mpr ⟨cap, allowance ht hidden hB⟩

/-- Two probes and two rivals with unit positive deficit. -/
def pair (N : ℕ) (i j : Bool) : ℝ :=
  if i then (if j then (N : ℝ) - 1 else -1) else (if j then -1 else 0)

/-- The factor 1/(N+1) cannot be decreased, for any positive budget. -/
theorem sharp (N : ℕ) (hN : 1 ≤ N) :
    Hidden (pair N) 0 (fun _ => 1) N ∧
    (∀ i, deficit 0 (pair N i) = 1) ∧
    (∀ (p : Bool → ℝ), p ∈ stdSimplex ℝ Bool → ∀ a : ℝ,
      (∀ j, 0 ≤ mean (pair N) p j + a) → 1 / ((N : ℝ) + 1) ≤ a) := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    simp only [Fintype.sum_bool, one_mul] at hb
    by_cases h : b true = 0
    · exact ⟨false, by simp [value, pair, h]⟩
    · have h₁ : 1 ≤ (b true : ℝ) := by exact_mod_cast (show 1 ≤ b true by omega)
      have h₂ : (b true : ℝ) + b false ≤ N := by exact_mod_cast hb
      refine ⟨true, ?_⟩
      simp [value, pair]
      linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hn)]
  · intro i
    cases i <;> simp [deficit, pair, max_eq_right (show 1 - (N : ℝ) ≤ 0 by linarith)]
  · intro p hp a ha
    have hs := hp.2
    have h₁ := ha false
    have h₂ := ha true
    simp [mean, pair] at h₁ h₂ hs
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N)]

#print axioms credit_mixture
#print axioms allowance
#print axioms words_iff
#print axioms Moves.robust_words
#print axioms Moves.robust_prefix
#print axioms sharp
end Replication.Fiber
