import TetraStereo.Replication.MarginRounding
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# How many rival scores can force a prescribed rounding loss?

All scores are real, with range at most one within each rival-minus-root row.
The resulting lower bound on the number of rivals has a binary entropy term
and an explicit square-root correction.
-/

noncomputable section
namespace Replication.Margin
open Finset Real
variable {ι β : Type*} [Fintype ι] [Nonempty ι] [Fintype β] [Nonempty β]

/-- Every row can be centered separately. -/
def UnitRange (v : ι → β → ℝ) : Prop :=
  ∀ i j l, v i j - v i l ≤ 1

omit [Fintype ι] [Nonempty ι] in
private lemma centered {v : ι → β → ℝ} (hv : UnitRange v) :
    ∃ c : ι → ℝ, ∀ i j, |2*(v i j - c i)| ≤ 1 := by
  choose x _ hx using fun i => exists_min_image univ (v i) univ_nonempty
  refine ⟨fun i => v i (x i) + 1/2, ?_⟩
  intro i j
  rw [abs_le]
  constructor <;> linarith [hx i j (mem_univ j), hv i j (x i)]

omit [Nonempty β] in
private lemma rounded_error (w : β → ℝ) (h : β → ℕ)
    (v : β → ℝ) (c : ℝ) (A : Finset β) [DecidableEq β]
    (hA : ∑ j, (w j - h j) = (A.card : ℝ)) :
    (∑ j ∈ A, 2*(v j-c)) - (∑ j, 2*(v j-c)*(w j-h j)) =
      2*∑ j, v j * (((h j + if j ∈ A then 1 else 0 : ℕ) : ℝ) - w j) := by
  have e : ∑ j, v j * (if j ∈ A then (1 : ℝ) else 0) = ∑ j ∈ A, v j := by
    simp
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sub, mul_add,
    sub_mul, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at *
  rw [e]
  linear_combination 2*c*hA

/-- One word of exactly the prescribed length achieves the simultaneous
one-sided approximation, for any real frequency, including a minimizer. -/
theorem simultaneous {v : ι → β → ℝ} (hv : UnitRange v)
    {a : ℝ} (ha : 0 < a) (N : ℕ) (w : β → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    ∃ p : β → ℕ, ∑ j, p j = N ∧ ∀ i,
      4*a*(∑ j, v i j * ((p j : ℝ) - N*w j)) ≤
      log (Fintype.card ι) + Fintype.card β * log (cosh a) + a*√(Fintype.card β : ℝ) := by
  classical
  let h (j : β) := ⌊(N : ℝ)*w j⌋₊
  let r (j : β) := (N : ℝ)*w j - h j
  have hr (j : β) : 0 ≤ r j :=
    sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw j)))
  have hr' (j : β) : r j < 1 := by
    unfold r h
    linarith only [Nat.lt_floor_add_one ((N : ℝ)*w j)]
  have hu : ∑ j, h j ≤ N := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    simpa [← mul_sum, hs] using sum_le_sum (s := univ) (fun j _ => sub_nonneg.mp (hr j))
  have ht : ∑ j, r j = ((N - ∑ j, h j : ℕ) : ℝ) := by
    simp only [r, sum_sub_distrib, ← mul_sum, hs, mul_one, Nat.cast_sub hu, Nat.cast_sum]
  obtain ⟨c,hc⟩ := centered hv
  obtain ⟨A,hA,bound⟩ := balanced_subset ha (fun i j => 2*(v i j - c i)) hc r hr hr' _ ht
  refine ⟨fun j => h j + if j ∈ A then 1 else 0, ?_, ?_⟩
  · simp [sum_add_distrib, hA, Nat.add_sub_of_le hu]
  intro i
  have eq := rounded_error (fun j => N*w j) h (v i) (c i) A (by rw [hA]; exact ht)
  have b := bound i
  unfold r at b
  rw [eq] at b
  linarith only [b]

/-- At w all rows are at most L. For every word of length N at least
one row reaches L + G/N per slot. Only the length-N layer is needed. -/
def ForcedLoss (v : ι → β → ℝ) (N : ℕ) (G : ℝ) : Prop :=
  ∃ (w : β → ℝ) (L : ℝ), (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
    (∀ i, ∑ j, v i j * w j ≤ L) ∧
    ∀ p : β → ℕ, ∑ j, p j = N → ∃ i, N*L + G ≤ ∑ j, v i j * (p j : ℝ)

/-- A finite lower bound on the number of rival rows. -/
theorem loss_bound {v : ι → β → ℝ} (hv : UnitRange v)
    {N : ℕ} {G : ℝ} (hG : ForcedLoss v N G) {a : ℝ} (ha : 0 < a) :
    4*a*G ≤ log (Fintype.card ι) + Fintype.card β * log (cosh a) +
      a*√(Fintype.card β : ℝ) := by
  obtain ⟨w,L,hw,hs,hl,hp⟩ := hG
  obtain ⟨p,hp',bound⟩ := simultaneous hv ha N w hw hs
  obtain ⟨i,hi⟩ := hp p hp'
  apply le_trans _ (bound i)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_sub, sum_sub_distrib]
  have h := mul_le_mul_of_nonneg_left (hl i) (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_sum] at h
  simp only [mul_left_comm (N : ℝ)] at h
  linarith only [hi,h]

/-- Binary relative entropy at success probability (1+x)/2 against a fair coin. -/
def rate (x : ℝ) : ℝ := ((1+x)*log (1+x) + (1-x)*log (1-x))/2

def tilt (x : ℝ) : ℝ := (log (1+x) - log (1-x))/2

private lemma tilt_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 < tilt x := by
  exact half_pos (sub_pos.mpr (log_lt_log (by linarith) (by linarith)))

private lemma rate_eq {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    rate x = x * tilt x - log (cosh (tilt x)) := by
  let z := (log (1+x) + log (1-x))/2
  have e : exp z * cosh (tilt x) = 1 := by
    rw [cosh_eq, ← mul_div_assoc, mul_add, ← exp_add, ← exp_add,
      show z + tilt x = log (1+x) by unfold z tilt; ring,
      show z + -tilt x = log (1-x) by unfold z tilt; ring,
      exp_log (by linarith), exp_log (by linarith)]
    ring
  have he := congrArg log e
  rw [log_mul (exp_pos z).ne' (cosh_pos _).ne', log_exp, log_one] at he
  unfold rate
  rw [show log (cosh (tilt x)) = -z by linarith only [he]]
  unfold z tilt
  ring

/-- Finite entropy obstruction at a fraction x of d/(4N). -/
theorem entropy_bound {v : ι → β → ℝ} (hv : UnitRange v)
    {N : ℕ} {G x : ℝ} (hG : ForcedLoss v N G)
    (hx : 0 < x) (hx' : x < 1) (h : x * Fintype.card β ≤ 4*G) :
    Fintype.card β * rate x - tilt x * √(Fintype.card β : ℝ) ≤ log (Fintype.card ι) := by
  have ha := tilt_pos hx hx'
  rw [rate_eq hx hx']
  linarith only [mul_le_mul_of_nonneg_right h ha.le, loss_bound hv hG ha]

/-- A concrete integer consequence with no logarithms in the statement.
The required total loss is 3d/20. -/
theorem three_fifths {v : ι → β → ℝ} (hv : UnitRange v)
    {N : ℕ} {G : ℝ} (hG : ForcedLoss v N G)
    (hd : 100 ≤ Fintype.card β) (h : 3 * Fintype.card β ≤ (20 : ℝ)*G) :
    32 ^ Fintype.card β ≤ 25 ^ Fintype.card β * (Fintype.card ι)^2 := by
  let d := (Fintype.card β : ℝ)
  have hd' : 100 ≤ d := by unfold d; exact_mod_cast hd
  have hs : √d ≤ d/10 := by
    nlinarith [sq_sqrt (show 0 ≤ d by linarith)]
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hb := loss_bound hv hG hp
  rw [cosh_log (by norm_num : (0 : ℝ) < 2), show ((2 : ℝ) + 2⁻¹)/2 = 5/4 by norm_num] at hb
  have hn : d/2 ≤ 4*G - √d := by unfold d at *; linarith
  have hm := mul_le_mul_of_nonneg_left hn hp.le
  have he : log (32 : ℝ) = log 25 + log 2 - 2*log (5/4) := by
    rw [show (32 : ℝ) = 25*2/(5/4)^2 by norm_num, log_div (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  norm_num only [Nat.cast_ofNat]
  unfold d at hm
  linarith only [hb,hm,congrArg (fun t => (Fintype.card β : ℝ)*t) he]

#print axioms simultaneous
#print axioms loss_bound
#print axioms entropy_bound
#print axioms three_fifths

end Replication.Margin
