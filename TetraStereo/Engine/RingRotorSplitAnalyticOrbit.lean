import TetraStereo.Engine.RingRotorSplitInverseBinary
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extremal responses and uniqueness of bounded inverse orbits

For a positive fractional linear map, scaling a tail by R ≥ 1 scales
its response above the zero-tail baseline by at most R. This comparison
proves uniqueness by a supremum argument without differentiating the map.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge Set Filter

def response (p : Pair) (x t : ℝ) := step p.v x p.u t
def tip (p : Pair) (x : ℝ) := infoAt (fun _ => p) 0 x

variable {p q : Pair} {x a b : ℝ}

theorem tail_mono (p : Pair) (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) :
    response p x a ≤ response p x b := by
  have hb := ha.trans hab
  unfold response
  rw [← sub_nonneg,difference p hx hb ha]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab)) (by positivity)

theorem head_strict (hu : p.u < q.u) (hv : p.v = q.v) (hx : 0 < x) (ha : 0 ≤ a) :
    response p x a < response q x a := by
  have hp := p.hu
  have hq := q.hu
  have hr := q.hv
  unfold response step
  rw [hv]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact add_lt_add_of_lt_of_le
    (by nlinarith [mul_pos hr (sub_pos.mpr hu)])
    (mul_le_mul_of_nonneg_right (by nlinarith) ha)

theorem tail_inj (p : Pair) (hx : 0 < x) (hn : x ≠ critical p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : response p x a = response p x b) : a = b := by
  have he : p.u-p.v*x ≠ 0 := by
    intro he
    apply hn
    rw [critical,eq_div_iff p.hv.ne',mul_comm]
    exact (sub_eq_zero.mp he).symm
  have hs := sub_eq_zero.mpr h
  unfold response at hs
  rw [difference p hx ha hb] at hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hs).resolve_right
    (by positivity))).resolve_left (pow_ne_zero _ he))

theorem tail_cont (p : Pair) (hx : 0 < x) (ha : 0 ≤ a) :
    ContinuousOn (response p x) (Icc a b) := by
  unfold response step
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro t ht
  have := ha.trans ht.1
  positivity

theorem shift_value {S T : ℕ → Pair} {i k : ℕ} (h : ∀ j, S (i+j) = T (k+j)) :
    infoAt S i x = infoAt T k x := by
  have he (n : ℕ) : window S i n = window T k n := by
    induction n generalizing i k with
    | zero => rfl
    | succ n ih =>
      rw [window,window,show S i = T k from h 0,ih]
      intro j
      rw [Nat.add_assoc,Nat.add_assoc]
      exact h _
  unfold infoAt
  simp_rw [he]

theorem tip_pos (p : Pair) (hx : 0 < x) : 0 < tip p x := info_pos _ _ _ hx

theorem tip_fixed (p : Pair) (hx : 0 < x) :
    response p x (tip p x) = tip p x := by
  have ht : infoAt (fun _ => p) 1 x = tip p x :=
    shift_value (T := fun _ => p) (k := 0) (fun _ => rfl)
  have h := unfold_infoAt (fun _ => p) 0 x hx
  unfold add at h
  rw [ht] at h
  exact h.symm

theorem tip_unique (p : Pair) (hx : 0 < x) (ha : 0 < a)
    (h : response p x a = a) : a = tip p x := by
  have hb := tip_pos p hx
  have h' := tip_fixed p hx
  unfold response step at h h'
  rw [div_eq_iff (by positivity)] at h h'
  apply mul_right_cancel₀ (show (p.u+p.v)^2 + x*a*tip p x ≠ 0 by positivity)
  linarith only [congrArg (fun t => t*tip p x) h,congrArg (fun t => t*a) h']

theorem clock_mono {S T : ℕ → Pair} (hx : 0 < x)
    (h : ∀ i, S i = T i ∨ ((S i).u < (T i).u ∧ (S i).v = (T i).v)) (i : ℕ) :
    infoAt S i x ≤ infoAt T i x := by
  have he (n : ℕ) : window S i n x ≤ window T i n x := by
    induction n generalizing i with
    | zero => exact le_rfl
    | succ n ih =>
      have h₁ := (window_regular S (i+1) n).1 x hx
      have h₂ := (window_regular T (i+1) n).1 x hx
      apply (tail_mono (S i) hx h₁ (ih (i+1))).trans
      change response (S i) x _ ≤ response (T i) x (window T (i+1) n x)
      rcases h i with h|h
      · rw [h]
      · exact (head_strict h.1 h.2 hx h₂).le
  exact le_of_tendsto_of_tendsto (converges S i hx) (converges T i hx)
    (Eventually.of_forall he)

theorem scale_defect (p : Pair) (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {R : ℝ} (hr : 1 ≤ R) (h : a ≤ R*b) :
    response p x a ≤ R * response p x b - (R-1)*response p x 0 := by
  apply (tail_mono p hx ha h).trans
  have hr' : 0 ≤ R := zero_le_one.trans hr
  have hs : (p.u-p.v*x)^2*(R*b)/(1+x+x*(R*b)) ≤
      R*((p.u-p.v*x)^2*b/(1+x+x*b)) := by
    rw [← mul_div_assoc, show (p.u-p.v*x)^2*(R*b) = R*((p.u-p.v*x)^2*b) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb hr) hx.le))
  apply le_of_mul_le_mul_left _ (show 0 < 1+x by positivity)
  unfold response
  have hz := weighted p hx (le_refl 0)
  simp only [mul_zero,zero_div,add_zero] at hz
  linarith only [hs,weighted p hx (mul_nonneg hr' hb),
    congrArg (fun t => R*t) (weighted p hx hb),congrArg (fun t => (R-1)*t) hz]

structure Alphabet (p q : Pair) (x : ℝ) : Prop where
  hu : p.u < q.u
  hv : p.v = q.v
  hx : 0 < x

def Binary (p q : Pair) (S : ℕ → Pair) := ∀ i, symbol p q (S i)
def orbit (S : ℕ → Pair) (x : ℝ) (A : ℕ → ℝ) :=
  ∀ i, response (S i) x (A (i+1)) = A i

namespace Alphabet
variable (h : Alphabet p q x)
include h

theorem bounds {S : ℕ → Pair} (hs : Binary p q S) (i : ℕ) :
    infoAt S i x ∈ Icc (tip p x) (tip q x) := by
  constructor
  · have he : tip p x = infoAt (fun _ => p) i x :=
      shift_value (S := fun _ => p) (i := 0) (fun _ => rfl)
    rw [he]
    apply clock_mono h.hx
    intro j
    rcases hs j with e|e
    · exact Or.inl e.symm
    · rw [e]; exact Or.inr ⟨h.hu,h.hv⟩
  · have he : tip q x = infoAt (fun _ => q) i x :=
      shift_value (S := fun _ => q) (i := 0) (fun _ => rfl)
    rw [he]
    apply clock_mono h.hx
    intro j
    rcases hs j with e|e
    · rw [e]; exact Or.inr ⟨h.hu,h.hv⟩
    · exact Or.inl e

theorem ordered : tip p x < tip q x := by
  have hle := (h.bounds (S := fun _ => p) (fun _ => Or.inl rfl) 0).2
  change tip p x ≤ tip q x at hle
  have hp := (tip_pos p h.hx).le
  exact (tip_fixed p h.hx).symm.trans_lt
    ((head_strict h.hu h.hv h.hx hp).trans_le
      ((tail_mono q h.hx hp hle).trans_eq (tip_fixed q h.hx)))

theorem orbit_le {S : ℕ → Pair} {A B : ℕ → ℝ} (hs : Binary p q S)
    (ha : orbit S x A) (hb : orbit S x B)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (ha' : ∀ i, A i ∈ Icc m M) (hb' : ∀ i, B i ∈ Icc m M) (i : ℕ) :
    A i ≤ B i := by
  have hpos (j : ℕ) := hm.trans_le (hb' j).1
  let f := fun j => A j / B j
  have hbd : BddAbove (range f) := by
    refine ⟨M/m,?_⟩
    rintro _ ⟨j,rfl⟩
    exact div_le_div₀ hM.le (ha' j).2 hm (hb' j).1
  let R := ⨆ j, f j
  have hle (j : ℕ) : A j ≤ R*B j := (div_le_iff₀ (hpos j)).mp (le_ciSup hbd j)
  suffices R ≤ 1 from (hle i).trans (mul_le_of_le_one_left (hpos i).le this)
  by_contra! hr
  let d := response p x 0
  have hd : 0 < d := by
    have hv := p.hv
    have hu := p.hu
    have hx := h.hx
    unfold d response step
    positivity
  let e := (R-1)*d/M
  have he : 0 < e := div_pos (mul_pos (sub_pos.mpr hr) hd) hM
  have ht : R ≤ R-e := by
    apply ciSup_le
    intro j
    apply (div_le_iff₀ (hpos j)).mpr
    have hbase : d ≤ response (S j) x 0 := by
      rcases hs j with h'|h'
      · rw [h']
      · rw [h']; exact (head_strict h.hu h.hv h.hx le_rfl).le
    have hstep := scale_defect (S j) h.hx (hm.le.trans (ha' (j+1)).1)
      (hpos (j+1)).le hr.le (hle (j+1))
    rw [ha j,hb j] at hstep
    have hδ : e*M = (R-1)*d := div_mul_cancel₀ _ hM.ne'
    linarith only [hstep,hδ,mul_le_mul_of_nonneg_left (hb' j).2 he.le,
      mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hr.le)]
  linarith only [ht,he]

end Alphabet
assert_kernel_only tail_mono
assert_kernel_only head_strict
assert_kernel_only tail_inj
assert_kernel_only tail_cont
assert_kernel_only shift_value
assert_kernel_only tip_fixed
assert_kernel_only tip_unique
assert_kernel_only clock_mono
assert_kernel_only scale_defect
assert_kernel_only Alphabet.bounds
assert_kernel_only Alphabet.ordered
assert_kernel_only Alphabet.orbit_le
end TetraStereo.Engine.RingSaddle.Inverse
end
