import TetraStereo.Engine.RingRotorSplitDepthNewLower
import TetraStereo.Engine.RingRotorSplitPaired

/-! # Molecular precision bounds at arbitrary online prefixes

Only an upper bound on the positive normalized position variances is
needed. These inequalities apply directly to the minimum-cost recursion.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

open Launch Bridge

variable {e : ℕ → ℝ} {c : ℝ}

def ratios (x : ℕ → ℝ) (i : ℕ) := exp (x i)

def prefixJ (a : ℝ) (x e : ℕ → ℝ) (n : ℕ) :=
  precision a (segment (timing (ratios x) e) 0 n)

def fullJ (a : ℝ) (x e : ℕ → ℝ) := ⨆ n, prefixJ a x e n

theorem prefix_full (he : ∀ i, 0 < e i) (a : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    prefixJ a x e n ≤ fullJ a x e := by
  apply le_ciSup _ n
  refine ⟨a^2+(ratios x 0)^2/e 0,?_⟩
  rintro _ ⟨j,rfl⟩
  exact Launch.ceiling (s := timing (ratios x) e) (fun i => (he i).le) (he 0) a j

theorem prefix_upper (ha : 0 ≤ a) (ha' : a ≤ 1) (he : ∀ i, 0 < e i)
    {x : ℕ → ℝ} {n : ℕ} (hh : ∀ j ≤ n, walk x j ≤ h) :
    prefixJ a x e n ≤ 4*n*exp (2*h) := by
  let s := timing (ratios x) e
  have hs (i : ℕ) : 0 ≤ (s i).2 := (he i).le
  have ht (j i : ℕ) (hi : i+j ≤ n) :
      precision a (segment s i j) * (exp (walk x i))^2 ≤ 4*j*exp (2*h) := by
    induction j generalizing i with
    | zero => simp [Launch.segment,precision]
    | succ j ih =>
      let y := precision a (segment s (i+1) j)
      let p := exp (walk x i)
      let q := exp (walk x (i+1))
      have hx : 0 ≤ y := precision_nonneg (segment_valid hs _ _)
      have hu := (step_minimum a (exp (x i)) p (he i) hx).2 (mem_range_self (-q))
      have heq : exp (x i)*p = q := by
        unfold p q
        rw [walk_step,exp_add,mul_comm]
      simp only [cost,heq,neg_add_cancel,zero_pow (by decide : 2 ≠ 0),zero_div,
        add_zero,neg_sq] at hu
      have hp : p ≤ exp h := exp_le_exp.mpr (hh _ (by omega))
      have hq : q ≤ exp h := exp_le_exp.mpr (hh _ (by omega))
      have hp' : 0 < p := exp_pos _
      have hq' : 0 < q := exp_pos _
      have hb : (-q-a*p)^2 ≤ 4 * exp (2*h) := by
        rw [show -q-a*p = -(q+a*p) by ring,neg_sq,two_mul h,exp_add]
        nlinarith only [sq_le_sq₀ (show 0 ≤ q+a*p by positivity)
          (show 0 ≤ 2*exp h by positivity) |>.mpr
            (by nlinarith only [hp,hq,mul_le_mul_of_nonneg_right ha' hp'.le])]
      have hz : y*q^2 ≤ 4*j*exp (2*h) := ih (i+1) (by omega)
      change step a (e i) (exp (x i)) y * p^2 ≤ _
      push_cast
      linarith only [hu,hb,hz]
  simpa [prefixJ,s,walk,word] using ht n 0 (by omega)

theorem scaled_step {b t r x y : ℝ} (hb : 0 < b) (ht : 0 < t) (hc : 1 ≤ c)
    (hh : b ≤ c*t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ c*y) :
    step a t r x ≤ c * step a b r y := by
  obtain ⟨z,hz⟩ := (step_minimum a r 1 hb hy).1
  have hw := (step_minimum a r 1 ht hx).2 (mem_range_self z)
  simp only [cost,one_pow,mul_one] at hz hw
  have hd : (z+r)^2/t ≤ c*((z+r)^2/b) := by
    rw [← mul_div_assoc,div_le_div_iff₀ ht hb]
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (z+r))]
  rw [← hz]
  nlinarith only [hw,hd,mul_le_mul_of_nonneg_left hc (sq_nonneg (z-a)),
    mul_le_mul_of_nonneg_right hxy (sq_nonneg z)]

theorem prefix_lower (he : ∀ i, 0 < e i) (hc : 1 ≤ c)
    (hb : ∀ i, e i ≤ c*exp (-(2*L))) (a : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    finiteJ a L x n ≤ c * prefixJ a x e n := by
  let t := exp (-(2*L))
  let s := timing (ratios x) e
  have ht (j i : ℕ) :
      info a t ((List.range' i j).map (ratios x)) ≤ c * precision a (segment s i j) := by
    induction j generalizing i with
    | zero => simp [info,Launch.segment,precision]
    | succ j ih =>
      rw [List.range'_succ,List.map_cons,info,Launch.segment,precision]
      exact scaled_step (he i) (exp_pos _) hc (hb i) (info_nonneg a (exp_pos _).le _)
        (precision_nonneg (segment_valid (s := s) (fun k => (he k).le) _ _)) (ih _)
  unfold finiteJ word prefixJ
  rw [List.range_eq_range',List.map_map]
  exact ht n 0

theorem full_after_exit (ha : 0 ≤ a) (hL : 0 < L) (he : ∀ i, 0 < e i) (hc : 1 ≤ c)
    (hb : ∀ i, e i ≤ c*exp (-(2*L))) {x : ℕ → ℝ} (hx : ∀ i, |x i| ≤ K)
    {n : ℕ} (hh : h ≤ frozen L h x n) :
    exp (2*h) ≤ charge a K n * (c * fullJ a x e) := by
  have hu := upper_info ha hL hx (n := n) (N := some (n+1)) (Nat.lt_succ_self n) hh
  exact hu.trans (mul_le_mul_of_nonneg_left ((prefix_lower he hc hb a x (n+1)).trans
    (mul_le_mul_of_nonneg_left (prefix_full he _ _ _) (zero_le_one.trans hc)))
    (zero_le_one.trans (charge_gt _ _ _).le))

assert_kernel_only prefix_upper
assert_kernel_only full_after_exit
end TetraStereo.Engine.RingSaddle.Depth
