import TetraStereo.Engine.RingRotorSplitDepthNewIID

/-! # How much information can a remote suffix add? -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

open Launch Mirror Bridge

theorem contract_step {x y r b : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hb : 0 < b)
    (ha : 0 ≤ a) (hr : a*b ≤ 2*r) :
    Bridge.step a b r y - Bridge.step a b r x ≤ r^2 * (y-x) := by
  have hn := hx.trans hy
  have hh : (r-a*b)^2 ≤ r^2 := by
    nlinarith only [mul_nonneg (mul_nonneg ha hb.le) (sub_nonneg.mpr hr)]
  have hp : 1 ≤ (1+b+b*y)*(1+b+b*x) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
  unfold Bridge.step
  rw [div_sub_div _ _ (by positivity) (by positivity),div_le_iff₀ (by positivity)]
  calc
    _ = (r-a*b)^2 * (y-x) := by ring
    _ ≤ r^2 * (y-x) := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hy)
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hy)) hp

variable {x e : ℕ → ℝ}

theorem propagate (ha : 0 ≤ a) (he : ∀ i, 0 < e i) (hs : ∀ i, a * e i ≤ 2 * exp (x i))
    (i n m : ℕ) :
    let s := timing (ratios x) e
    (precision a (Launch.segment s i (n+m)) - precision a (Launch.segment s i n)) * exp (2*walk x i)
      ≤ precision a (Launch.segment s (i+n) m) * exp (2*walk x (i+n)) := by
  let s := timing (ratios x) e
  have hh (j : ℕ) : 0 ≤ (s j).2 := (he j).le
  induction n generalizing i with
  | zero => simp [Launch.segment,precision]
  | succ n ih =>
    have hn := contract_step (a := a)
      (precision_nonneg (segment_valid hh (i+1) n))
      (prefix_mono hh a (i+1) (Nat.le_add_right n m)) (he i) ha (hs i)
    dsimp only
    rw [Nat.succ_add,Launch.segment,Launch.segment,precision,precision]
    apply le_trans (mul_le_mul_of_nonneg_right hn (exp_pos _).le)
    rw [show i+n.succ = i+1+n by omega,mul_comm ((exp (x i))^2),mul_assoc,
      ← exp_nat_mul,← exp_add,show (2:ℕ)*x i+2*walk x i = 2*walk x (i+1) by
        rw [walk_step]; push_cast; ring]
    exact ih (i+1)

theorem cut_cost (ha : 0 ≤ a) (ha' : a ≤ 1) (he : ∀ i, 0 < e i)
    (hb : ∀ i, exp (-(2*L))/2 ≤ e i) (i m k : ℕ)
    (hi : i < k) (hk : walk x k ≤ h-L)
    (hp : ∀ j, i ≤ j → j < k → walk x j ≤ h) :
    precision a (Launch.segment (timing (ratios x) e) i m) * exp (2*walk x i)
      ≤ (4*(k-i:ℝ)+2) * exp (2*h) := by
  let s := timing (ratios x) e
  have hh (j : ℕ) : 0 ≤ (s j).2 := (he j).le
  induction m generalizing i with
  | zero =>
    rw [Launch.segment,precision,zero_mul]
    have h' : (i:ℝ) < k := by exact_mod_cast hi
    exact mul_nonneg (by linarith) (exp_pos _).le
  | succ m ih =>
    let y := precision a (Launch.segment s (i+1) m)
    let p := exp (walk x i)
    let q := exp (walk x (i+1))
    have hx : 0 ≤ y := precision_nonneg (segment_valid hh _ _)
    have heq : exp (x i)*p = q := by unfold p q; rw [walk_step,exp_add,mul_comm]
    have hp' : p ≤ exp h := exp_le_exp.mpr (hp i le_rfl hi)
    have hp0 : 0 < p := exp_pos _
    have hp2 : p^2 ≤ exp (2*h) := by
      rw [two_mul,exp_add,← sq]
      exact pow_le_pow_left₀ hp0.le hp' 2
    have hp3 : exp (2*walk x i) = p^2 := by rw [two_mul,exp_add]; exact (sq p).symm
    change Bridge.step a (e i) (exp (x i)) y * _ ≤ _
    rw [hp3]
    rcases Nat.eq_or_lt_of_le hi with rfl|ht
    · have hu := (Bridge.step_minimum a (exp (x i)) p (he i) hx).2 (mem_range_self 0)
      simp only [Bridge.cost,heq,zero_add,zero_sub,neg_sq,zero_pow (by decide : 2 ≠ 0),
        mul_zero,add_zero] at hu
      have hq : q^2 / e i ≤ 2 * exp (2*h) := by
        rw [div_le_iff₀ (he i)]
        apply le_trans _ (mul_le_mul_of_nonneg_left (hb i) (by positivity : 0 ≤ 2*exp (2*h)))
        unfold q
        rw [show 2*exp (2*h)*(exp (-(2*L))/2) = exp (2*h)*exp (-(2*L)) by ring,
          ← exp_add,← exp_nat_mul]
        exact exp_le_exp.mpr (by push_cast; linarith)
      have hy := pow_le_pow_left₀ (mul_nonneg ha hp0.le)
        (mul_le_of_le_one_left hp0.le ha') 2
      push_cast
      linarith only [hu,hq,hy,hp2,exp_pos (2*h)]
    · have hu := (Bridge.step_minimum a (exp (x i)) p (he i) hx).2 (mem_range_self (-q))
      simp only [Bridge.cost,heq,neg_add_cancel,zero_pow (by decide : 2 ≠ 0),zero_div,
        add_zero,neg_sq] at hu
      have hq : q ≤ exp h := exp_le_exp.mpr (hp (i+1) (Nat.le_succ i) ht)
      have hq0 : 0 < q := exp_pos _
      have hw : (-q-a*p)^2 ≤ 4*exp (2*h) := by
        rw [show -q-a*p=-(q+a*p) by ring,neg_sq,two_mul h,exp_add]
        nlinarith only [pow_le_pow_left₀ (show 0 ≤ q+a*p by positivity)
          (show q+a*p ≤ 2*exp h by nlinarith only
            [hp',hq,mul_le_mul_of_nonneg_right ha' hp0.le]) 2]
      have hz : y*q^2 ≤ (4*((k:ℝ)-(↑(i+1:ℕ):ℝ))+2)*exp (2*h) := by
        rw [show q^2=exp (2*walk x (i+1)) by rw [two_mul,exp_add]; exact sq q]
        exact ih (i+1) ht (fun j hj hj' => hp j (by omega) hj')
      push_cast at hz
      linarith only [hu,hw,hz]

assert_kernel_only contract_step
assert_kernel_only propagate
assert_kernel_only cut_cost

end TetraStereo.Engine.RingSaddle.Depth
