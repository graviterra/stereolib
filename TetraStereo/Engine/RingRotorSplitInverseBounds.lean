import TetraStereo.Engine.RingRotorSplitInverseLimit

/-!
# Uniform attenuation by a common initial segment

An exact inverse need not be stable. These estimates hold simultaneously
at all positive variances, for any two tails with bounded coefficients.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge Filter

def Small (ρ : ℝ) (p : Pair) := p.u ≤ ρ ∧ p.v ≤ ρ
def cap (ρ : ℝ) := 4*ρ^2/(1-ρ^2)

theorem contraction {p : Pair} {x a b ρ : ℝ} (hp : Small ρ p)
    (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |step p.v x p.u a - step p.v x p.u b| ≤ ρ^2 * |a-b| := by
  have hu := p.hu
  have hv := p.hv
  have hr := hu.trans_le hp.1
  have hd : 0 < (1+x+x*a)*(1+x+x*b) := by positivity
  have hs : (p.u-p.v*x)^2 ≤ (ρ*(1+x))^2 := by
    apply sq_le_sq'
    · nlinarith [mul_le_mul_of_nonneg_right hp.2 hx.le]
    · nlinarith [hp.1]
  have ht : (1+x)^2 ≤ (1+x+x*a)*(1+x+x*b) := by
    rw [sq]
    exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  rw [difference p hx ha hb, abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_pos hd, div_le_iff₀ hd]
  calc
    _ ≤ (ρ*(1+x))^2 * |a-b| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _ = ρ^2 * |a-b| * (1+x)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

theorem cap_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) : 0 ≤ cap ρ :=
  div_nonneg (by positivity) (by nlinarith)

theorem bounded_step {p : Pair} {x a ρ : ℝ} (hp : Small ρ p) (hr : ρ < 1)
    (hx : 0 < x) (ha : 0 ≤ a) (h : (1+x)*a ≤ cap ρ) :
    (1+x)*step p.v x p.u a ≤ cap ρ := by
  have hu := p.hu
  have hv := p.hv
  have hρ := hu.trans_le hp.1
  have hd : 1-ρ^2 ≠ 0 := ne_of_gt (by nlinarith)
  have hb := (le_abs_self _).trans (contraction hp hx ha (le_refl 0))
  rw [sub_zero,abs_of_nonneg ha] at hb
  have hw := weighted p hx (le_refl 0)
  simp only [mul_zero, zero_div, add_zero, total] at hw
  have hs : (p.u+p.v)^2 ≤ 4*ρ^2 := by
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ p.u+p.v)
      (add_le_add hp.1 hp.2)]
  have hc : cap ρ * (1-ρ^2) = 4*ρ^2 := div_mul_cancel₀ _ hd
  nlinarith only [hc,hs,hw,mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+x by positivity),
    mul_le_mul_of_nonneg_left h (sq_nonneg ρ)]

theorem bounded_window {S : ℕ → Pair} {ρ x : ℝ} (hS : ∀ i, Small ρ (S i))
    (hr : ρ < 1) (hx : 0 < x) (i n : ℕ) : (1+x)*window S i n x ≤ cap ρ := by
  induction n generalizing i with
  | zero =>
    rw [window,mul_zero]
    exact cap_nonneg ((S i).hu.le.trans (hS i).1) hr
  | succ n ih =>
    exact bounded_step (hS i) hr hx ((window_regular S (i+1) n).1 x hx) (ih (i+1))

theorem bounded_info {S : ℕ → Pair} {ρ x : ℝ} (hS : ∀ i, Small ρ (S i))
    (hr : ρ < 1) (hx : 0 < x) (i : ℕ) : (1+x)*infoAt S i x ≤ cap ρ :=
  le_of_tendsto ((converges S i hx).const_mul _)
    (Eventually.of_forall (bounded_window hS hr hx i))

theorem attenuate {p : Pair} {ρ x a b : ℝ} {n : ℕ} (hp : Small ρ p) (hx : 0 < x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (1+x)*|a-b| ≤ (ρ^2)^n * cap ρ) :
    (1+x)*|step p.v x p.u a - step p.v x p.u b| ≤ (ρ^2)^(n+1) * cap ρ := by
  calc
    _ ≤ (1+x)*(ρ^2 * |a-b|) :=
      mul_le_mul_of_nonneg_left (contraction hp hx ha hb) (by positivity)
    _ = ρ^2 * ((1+x)*|a-b|) := by ring
    _ ≤ ρ^2 * ((ρ^2)^n * cap ρ) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

theorem stability {S T : ℕ → Pair} {ρ x : ℝ} (hS : ∀ i, Small ρ (S i))
    (hT : ∀ i, Small ρ (T i)) (hr : ρ < 1) (hx : 0 < x) (i m : ℕ)
    (h : ∀ j < m, S (i+j) = T (i+j)) :
    (1+x)*|infoAt S i x-infoAt T i x| ≤ (ρ^2)^m * cap ρ := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero,one_mul,← abs_of_pos (show 0 < 1+x by positivity),← abs_mul,abs_le]
    have h₁ := (info_pos S i x hx).le
    have h₂ := (info_pos T i x hx).le
    constructor <;> nlinarith [bounded_info hS hr hx i,bounded_info hT hr hx i]
  | succ m ih =>
    have he := h 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at he
    rw [unfold_infoAt S i x hx, unfold_infoAt T i x hx, ←he]
    refine attenuate (hS i) hx ((info_pos S _ x hx).le) ((info_pos T _ x hx).le)
      (ih (i+1) ?_)
    intro j hj
    rw [Nat.add_assoc,Nat.add_comm 1 j]
    exact h (j+1) (Nat.succ_lt_succ hj)

theorem bounded_record {l : List Pair} {ρ x : ℝ} (hl : ∀ p ∈ l, Small ρ p)
    (hρ : 0 ≤ ρ) (hr : ρ < 1) (hx : 0 < x) : (1+x)*record l x ≤ cap ρ := by
  induction l with
  | nil =>
    rw [record,mul_zero]
    exact cap_nonneg hρ hr
  | cons p l ih =>
    exact bounded_step (hl p (by simp)) hr hx ((record_regular l).1 x hx)
      (ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)))

theorem finite_stability {l a b : List Pair} {ρ x : ℝ}
    (hl : ∀ p ∈ l, Small ρ p) (ha : ∀ p ∈ a, Small ρ p) (hb : ∀ p ∈ b, Small ρ p)
    (hρ : 0 ≤ ρ) (hr : ρ < 1) (hx : 0 < x) :
    (1+x)*|record (l++a) x-record (l++b) x| ≤ (ρ^2)^l.length * cap ρ := by
  induction l with
  | nil =>
    simp only [List.length_nil,List.nil_append,pow_zero,one_mul]
    rw [← abs_of_pos (show 0 < 1+x by positivity),← abs_mul,abs_le]
    have h₁ := (record_regular a).1 x hx
    have h₂ := (record_regular b).1 x hx
    constructor <;> nlinarith [bounded_record ha hρ hr hx,bounded_record hb hρ hr hx]
  | cons p l ih =>
    exact attenuate (hl p (by simp)) hx ((record_regular (l++a)).1 x hx)
      ((record_regular (l++b)).1 x hx) (ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)))

assert_kernel_only bounded_record
assert_kernel_only finite_stability
assert_kernel_only contraction
assert_kernel_only bounded_step
assert_kernel_only bounded_window
assert_kernel_only bounded_info
assert_kernel_only attenuate
assert_kernel_only stability
end TetraStereo.Engine.RingSaddle.Inverse
end
