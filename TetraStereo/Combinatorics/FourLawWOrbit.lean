import TetraStereo.Combinatorics.FourLawWRise

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

variable (K : Projector x)

def walk (b : Word n) (t : ℝ) (f : Scalar n) : ℕ → Scalar n
  | 0 => f
  | j+1 => advance K b t (walk b t f j)

theorem walk_cost (b : Word n) (t : ℝ) (o : Order raw 2 f) (j : ℕ) :
    Order raw 2 (walk K b t f j) := by
  cases j with
  | zero => exact o
  | succ j => exact stays _ _ _ _

theorem shift (b : Word n) (t : ℝ) (f : Scalar n) (j : ℕ) :
    walk K b t (advance K b t f) j = walk K b t f (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (advance K b t) ih

theorem reflect (b : Word n) (t : ℝ) (o : Order raw 2 f) (q : Order raw 2 g) (j : ℕ) :
    dot x (walk K b t f j) g = dot x f (walk K b t g j) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [walk,mixed K b t (walk_cost K b t o j) q,ih (stays K b t g),shift]

theorem target_bound (hb : b ∈ blocks x) (t : ℝ) (o : Order raw 2 f) (j : ℕ) :
    scoreAt x b (walk K b t f j) ≤ mass x (walk K b t (K.P b) j) * mass x f := by
  apply (at_target hb _).trans
  rw [← K.rep b hb _ (walk_cost K b t o j),← reflect K b t (K.cost b) o]
  exact cs _ _ _

theorem growth (s : Safe x b t) (o : Order raw 2 f) {a : ℝ} (ha : 1 < a)
    (h : a * mass x f ≤ rate x b t f) (j : ℕ) :
    (a^2)^j * mass x f ≤ mass x (walk K b t f j) ∧
    a * mass x (walk K b t f j) ≤ rate x b t (walk K b t f j) := by
  induction j with
  | zero => simp [walk,h]
  | succ j ih =>
    obtain ⟨l,u⟩ := amplify K s (walk_cost K b t o j) (by linarith : 0 ≤ a) ih.2
    rw [walk,pow_succ',mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 (sq_nonneg _)).trans l,u⟩

/-- One positive witness forces unbounded growth of the orbit of
the kernel row. The witness itself need not be used as the seed. -/
theorem escape (hb : b ∈ blocks x) (s : Safe x b t) (ht : 0 < t) (o : Order raw 2 f)
    (win0 : 0 < scoreAt x b f) (R : ℝ) :
    ∃ j, R < mass x (walk K b t (K.P b) j) := by
  have hm : 0 < mass x f := (win0.trans_le (at_target hb f)).trans_le
    (single_le_sum (f := fun z => f z ^ 2) (fun _ _ => sq_nonneg _) hb)
  let a := rate x b t f / mass x f
  have ha : 1 < a := by
    unfold a
    rw [lt_div_iff₀ hm,rate_eq]
    linarith [mul_pos ht win0]
  have h : a * mass x f ≤ rate x b t f := (div_mul_cancel₀ _ hm.ne').le
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (t*R / (a-1)) (by nlinarith : 1 < a^2)
  refine ⟨j,?_⟩
  have steep := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by linarith : 0 < a-1)).mp hj) hm
  obtain ⟨l,u⟩ := growth K s o ha h j
  rw [rate_eq] at u
  have high := mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ a-1)
  have low := mul_le_mul_of_nonneg_left (target_bound K hb t o j) ht.le
  by_contra! flat
  have end0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right flat hm.le) ht.le
  linarith only [steep,u,high,low,end0]

assert_kernel_only target_bound
assert_kernel_only escape

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
