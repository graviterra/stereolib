import TetraStereo.Gaussian.PrimaryLaw

/-!
# Graviterra — the response curve for one irreducible polynomial

For arity a, degree d and allocated real budget x, a block of length
i + 1 contributes at most min(a, x / (d (i+1))). After averaging over the
primary distribution, every unit segment has an explicit slope and is a
supporting line on the whole nonnegative half-line.
-/

noncomputable section
namespace Graviterra.Primary
open Filter Finset

def clipped (a d i : ℕ) (x : ℝ) := min (a:ℝ) (x / (d * ((i:ℝ)+1)))

def rate (a d n i : ℕ) : ℝ :=
  if n / (a*d) ≤ i then 1 / (d * ((i:ℝ)+1)) else 0

theorem clipped_nonneg (a d i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ clipped a d i x := le_min (by positivity) (by positivity)

theorem clipped_tangent {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (n i : ℕ) (x : ℝ) :
    clipped a d i x - clipped a d i n ≤ rate a d n i * (x - n) ∧
    clipped a d i ((n:ℝ)+1) - clipped a d i n = rate a d n i := by
  have pos : 0 < (d:ℝ) * ((i:ℝ)+1) := by positivity
  have rel : n / (a*d) ≤ i ↔ n < (i+1) * (a*d) :=
    (Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul (Nat.mul_pos ha hd)))
  unfold clipped rate
  simp only [rel]
  split
  next h =>
    have e : (n:ℝ) + 1 ≤ (a:ℝ) * (d * ((i:ℝ)+1)) := by
      have t : (n:ℝ) + 1 ≤ ((i:ℝ)+1) * (a*d) := by exact_mod_cast (show n+1 ≤ (i+1) * (a*d) from h)
      linarith
    rw [min_eq_right ((div_le_iff₀ pos).mpr (show (n:ℝ) ≤ _ by linarith)),
      min_eq_right ((div_le_iff₀ pos).mpr e)]
    constructor
    · apply (sub_le_sub_right (min_le_right (a:ℝ) (x / (d * ((i:ℝ)+1)))) _).trans
      exact le_of_eq (by ring)
    ring
  next h =>
    have e : (a:ℝ) * (d * ((i:ℝ)+1)) ≤ n := by
      have t : ((i:ℝ)+1) * (a*d) ≤ n := by exact_mod_cast le_of_not_gt h
      linarith
    rw [min_eq_left ((le_div_iff₀ pos).mpr e),
      min_eq_left ((le_div_iff₀ pos).mpr (show _ ≤ (n:ℝ)+1 by linarith)), zero_mul, sub_self]
    exact ⟨sub_nonpos.mpr (min_le_left _ _),rfl⟩

namespace Profile
variable (P : Profile) {a d : ℕ}

def response (a d : ℕ) (x : ℝ) := ∑' i, P.weight i * clipped a d i x

def slope (a d n : ℕ) := P.step (n / (a*d)) / (d:ℝ)

theorem response_zero (a d : ℕ) : P.response a d 0 = 0 := by
  simp [response, clipped]

theorem response_nonneg (a d : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.response a d x :=
  tsum_nonneg (fun i => mul_nonneg (P.weight_nonneg i) (clipped_nonneg _ _ _ hx))

theorem response_series (a d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun i => P.weight i * clipped a d i x) (P.response a d x) :=
  (Summable.of_nonneg_of_le
    (fun i => mul_nonneg (P.weight_nonneg i) (clipped_nonneg _ _ _ hx))
    (fun i => mul_le_mul_of_nonneg_left (min_le_left _ _) (P.weight_nonneg i))
    (P.weight_summable.mul_right (a:ℝ))).hasSum

theorem step_series (k : ℕ) :
    HasSum (fun i => if k ≤ i then P.weight i / ((i:ℝ)+1) else 0) (P.step k) := by
  apply ((P.recover (k+1)).sub (P.recover k)).congr
  intro s
  refine sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [← mul_sub, share_step]
  split <;> simp [div_eq_mul_inv]

theorem slope_series (a d n : ℕ) :
    HasSum (fun i => P.weight i * rate a d n i) (P.slope a d n) := by
  apply ((P.step_series (n/(a*d))).div_const (d:ℝ)).congr_fun
  intro i
  unfold rate
  split <;> simp [div_eq_mul_inv]
  ring

theorem slope_nonneg (a d n : ℕ) : 0 ≤ P.slope a d n :=
  div_nonneg (P.step_nonneg _) (by positivity)

theorem slope_anti (a d : ℕ) : Antitone (P.slope a d) := by
  have hs : Antitone P.step := antitone_nat_of_succ_le P.concave
  exact fun _ _ h => div_le_div_of_nonneg_right (hs (Nat.div_le_div_right h)) (by positivity)

theorem increment (ha : 0 < a) (hd : 0 < d) (n : ℕ) :
    P.response a d ((n:ℝ)+1) - P.response a d n = P.slope a d n := by
  apply ((P.response_series a d (show 0 ≤ (n:ℝ)+1 by positivity)).sub
    (P.response_series a d (show 0 ≤ (n:ℝ) by positivity))).unique
  apply (P.slope_series a d n).congr_fun
  intro i
  dsimp only
  rw [← mul_sub, (clipped_tangent ha hd n i 0).2]

theorem tangent (ha : 0 < a) (hd : 0 < d) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.response a d x - P.response a d n ≤ P.slope a d n * (x - n) := by
  have h := (P.response_series a d hx).sub
    (P.response_series a d (show 0 ≤ (n:ℝ) by positivity))
  have j := (P.slope_series a d n).mul_right (x - n)
  rw [← h.tsum_eq, ← j.tsum_eq]
  apply h.summable.tsum_le_tsum _ j.summable
  intro i
  dsimp only
  rw [← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (clipped_tangent ha hd n i x).1 (P.weight_nonneg i)

end Profile
end Graviterra.Primary

#print axioms Graviterra.Primary.Profile.slope_series
#print axioms Graviterra.Primary.Profile.increment
#print axioms Graviterra.Primary.Profile.tangent
