import TetraStereo.Engine.RingRotorSplitAnalytic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Calibration and exact scale symmetry

Incoming sigma at index zero is one. Consequently sigma at index i+1
is the kick amplitude of step i, and elapsed n counts n completed steps.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Finset

structure Physical where
  r : ℕ → ℝ
  damping : ℕ → ℝ
  sigma : ℕ → ℝ
  hr : ∀ i, 0 < r i
  ha : ∀ i, 0 < damping i
  hs : ∀ i, 0 < sigma i
  initial : sigma 0 = 1

namespace Physical
def pairs (P : Physical) (i : ℕ) : Pair :=
  ⟨P.sigma i / P.sigma (i+1) * P.r i, P.sigma i / P.sigma (i+1) * P.damping i,
    mul_pos (div_pos (P.hs _) (P.hs _)) (P.hr _),
    mul_pos (div_pos (P.hs _) (P.hs _)) (P.ha _)⟩

def rescaled (P Q : Physical) :=
  ∃ d : ℕ → ℝ, d 0 = 1 ∧ (∀ i, 0 < d i) ∧ ∀ i,
    Q.sigma i = d i * P.sigma i ∧
    Q.r i = d (i+1)/d i * P.r i ∧ Q.damping i = d (i+1)/d i * P.damping i

theorem symmetry (P Q : Physical) : P.pairs = Q.pairs ↔ rescaled P Q := by
  constructor
  · intro he
    refine ⟨fun i => Q.sigma i / P.sigma i,by simp [P.initial,Q.initial],
      fun i => div_pos (Q.hs i) (P.hs i),fun i => ?_⟩
    have hp := (P.hs i).ne'
    have hp' := (P.hs (i+1)).ne'
    have hq := (Q.hs i).ne'
    have hq' := (Q.hs (i+1)).ne'
    refine ⟨(div_mul_cancel₀ _ hp).symm,?_,?_⟩
    · have hu := congrArg Pair.u (congrFun he i)
      simp only [pairs] at hu
      field_simp at hu ⊢
      linarith only [hu]
    · have hv := congrArg Pair.v (congrFun he i)
      simp only [pairs] at hv
      field_simp at hv ⊢
      linarith only [hv]
  · rintro ⟨d,_,hd,h⟩
    funext i
    have hi := (hd i).ne'
    have hj := (hd (i+1)).ne'
    have hp := (P.hs (i+1)).ne'
    apply Pair.ext <;> simp only [pairs,(h i).1,(h (i+1)).1,(h i).2.1,(h i).2.2] <;>
      field_simp

theorem physical_samples {D : Set ℝ} (hd : Samples D) (P Q : Physical) :
    Set.EqOn (infoAt P.pairs 0) (infoAt Q.pairs 0) D ↔ rescaled P Q :=
  (infinite_samples hd _ _).trans (symmetry _ _)

def elapsed (h : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, h i
def moment (S : ℕ → Pair) (n : ℕ) :=
  ∑ j ∈ range n, 1 / (∏ i ∈ range (j+1), (S i).v)^2

structure Thermal (P : Physical) (γ κ : ℝ) (h : ℕ → ℝ) : Prop where
  hg : 0 < γ
  hk : 0 < κ
  ht : ∀ i, 0 < h i
  damp : ∀ i, P.damping i = Real.exp (-γ*h i)
  var : ∀ i, P.sigma (i+1)^2 = κ*(1-P.damping i^2)

variable {P Q : Physical} {γ κ : ℝ} {h k : ℕ → ℝ}

theorem Thermal.product (H : Thermal P γ κ h) (n : ℕ) :
    (∏ i ∈ range n, (P.pairs i).v) = Real.exp (-γ*elapsed h n)/P.sigma n := by
  induction n with
  | zero => simp [elapsed,P.initial]
  | succ n ih =>
    rw [prod_range_succ,ih,show elapsed h (n+1) = elapsed h n + h n from sum_range_succ h n,
      mul_add,Real.exp_add]
    simp only [pairs,H.damp]
    have hs := (P.hs n).ne'
    have hs' := (P.hs (n+1)).ne'
    field_simp

private theorem exp_sq (γ t : ℝ) :
    Real.exp (-γ*t)^2 = (Real.exp (2*γ*t))⁻¹ := by
  rw [sq,← Real.exp_add,← Real.exp_neg]
  congr 1
  ring

theorem Thermal.elapsed_identity (H : Thermal P γ κ h) (n : ℕ) :
    moment P.pairs n = κ*(Real.exp (2*γ*elapsed h n)-1) := by
  induction n with
  | zero => simp [moment,elapsed]
  | succ n ih =>
    rw [moment,sum_range_succ,← moment,ih,H.product,div_pow,exp_sq,H.var,H.damp,exp_sq,
      show elapsed h (n+1) = elapsed h n + h n from sum_range_succ h n,
      mul_add,Real.exp_add]
    field_simp
    ring

theorem elapsed_unique (H : Thermal P γ κ h) (J : Thermal Q γ κ k) {n : ℕ}
    (he : ∀ i < n, P.pairs i = Q.pairs i) : elapsed h n = elapsed k n := by
  have he' : moment P.pairs n = moment Q.pairs n := by
    refine sum_congr rfl (fun i hi => ?_)
    have heq : (∏ j ∈ range (i+1), (P.pairs j).v) =
        ∏ j ∈ range (i+1), (Q.pairs j).v := by
      apply prod_congr rfl
      intro j hj
      rw [he j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt (mem_range.mp hi))]
    rw [heq]
  rw [H.elapsed_identity,J.elapsed_identity] at he'
  have ee := Real.exp_injective (sub_left_inj.mp (mul_left_cancel₀ H.hk.ne' he'))
  exact mul_left_cancel₀ (mul_pos two_pos H.hg).ne' ee

theorem thermal_samples {D : Set ℝ} (hd : Samples D)
    (H : Thermal P γ κ h) (J : Thermal Q γ κ k)
    (he : Set.EqOn (infoAt P.pairs 0) (infoAt Q.pairs 0) D) :
    h = k ∧ P.r = Q.r ∧ P.damping = Q.damping ∧ P.sigma = Q.sigma := by
  have hp := (infinite_samples hd _ _).mp he
  have ht (n : ℕ) : elapsed h n = elapsed k n :=
    elapsed_unique H J (fun i _ => congrFun hp i)
  have th : h = k := by
    funext i
    have hh := ht (i+1)
    simp only [elapsed,sum_range_succ] at hh
    change elapsed h i + h i = elapsed k i + k i at hh
    rw [ht i] at hh
    exact add_left_cancel hh
  subst k
  have ha : P.damping = Q.damping := funext fun i => (H.damp i).trans (J.damp i).symm
  have hs : P.sigma = Q.sigma := by
    funext i
    cases i with
    | zero => exact P.initial.trans Q.initial.symm
    | succ n =>
      have hv := H.var n
      rw [ha,← J.var] at hv
      nlinarith [P.hs (n+1),Q.hs (n+1)]
  refine ⟨rfl,?_,ha,hs⟩
  funext i
  have hh := congrArg Pair.u (congrFun hp i)
  simp only [pairs,hs] at hh
  exact mul_left_cancel₀ (div_pos (Q.hs _) (Q.hs _)).ne' hh


/-- In a record of n+1 steps the code determines every pair before
the final index n, together with its total. -/
theorem segment_code {S T : ℕ → Pair} (i n : ℕ)
    (he : code (segment S i (n+1)) = code (segment T i (n+1))) :
    (∀ j < n, S (i+j) = T (i+j)) ∧ total (S (i+n)) = total (T (i+n)) := by
  induction n generalizing i with
  | zero =>
    simp only [segment,code,List.cons.injEq,Prod.mk.injEq,and_true] at he
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,he⟩
  | succ n ih =>
    have hh : (S i).u = (T i).u ∧ (S i).v = (T i).v ∧
        code (segment S (i+1) (n+1)) = code (segment T (i+1) (n+1)) := by
      simp only [segment,code,List.cons.injEq] at he
      exact ⟨(Prod.mk.inj he.1).1,(Prod.mk.inj he.1).2,he.2⟩
    obtain ⟨h₁,h₂⟩ := ih (i+1) hh.2.2
    constructor
    · intro j hj
      cases j with
      | zero => exact Pair.ext hh.1 hh.2.1
      | succ j =>
        have ht := h₁ j (Nat.lt_of_succ_lt_succ hj)
        rw [Nat.add_assoc,Nat.add_comm 1 j] at ht
        exact ht
    · rw [Nat.add_assoc,Nat.add_comm 1 n] at h₂
      exact h₂

theorem thermal_prefix {D : Set ℝ} (hd : Samples D) {n : ℕ}
    (H : Thermal P γ κ h) (J : Thermal Q γ κ k)
    (he : Set.EqOn (window P.pairs 0 (n+1)) (window Q.pairs 0 (n+1)) D) :
    (∀ i < n, P.pairs i = Q.pairs i) ∧
    total (P.pairs n) = total (Q.pairs n) ∧
    ∀ i < n, h i = k i := by
  rw [← segment_record,← segment_record] at he
  obtain ⟨hp,hs⟩ := segment_code 0 n ((finite_samples hd _ _).mp he)
  simp only [Nat.zero_add] at hp hs
  refine ⟨hp,hs,fun i hi => ?_⟩
  have ha (j : ℕ) (hj : j ≤ n) :=
    elapsed_unique H J (n := j) (fun t ht => hp t (ht.trans_le hj))
  have ha' := ha (i+1) hi
  unfold elapsed at ha'
  rw [sum_range_succ,sum_range_succ] at ha'
  change elapsed h i + h i = elapsed k i + k i at ha'
  rw [ha i hi.le] at ha'
  exact add_left_cancel ha'

/-- A known total duration separates even the last two coefficients. -/
theorem thermal_finite {D : Set ℝ} (hd : Samples D) {n : ℕ}
    (H : Thermal P γ κ h) (J : Thermal Q γ κ k)
    (he : Set.EqOn (window P.pairs 0 (n+1)) (window Q.pairs 0 (n+1)) D)
    (htotal : elapsed h (n+1) = elapsed k (n+1)) :
    ∀ i ≤ n, h i = k i ∧ P.r i = Q.r i ∧ P.damping i = Q.damping i ∧
      P.sigma (i+1) = Q.sigma (i+1) := by
  obtain ⟨hp,hu,ht⟩ := thermal_prefix hd H J he
  have th (i : ℕ) (hi : i ≤ n) : h i = k i := by
    rcases hi.eq_or_lt with rfl|hi
    · have hh := elapsed_unique H J hp
      unfold elapsed at htotal hh
      rw [sum_range_succ,sum_range_succ,hh] at htotal
      exact add_left_cancel htotal
    · exact ht i hi
  have ha (i : ℕ) (hi : i ≤ n) : P.damping i = Q.damping i := by
    rw [H.damp,J.damp,th i hi]
  have hs (i : ℕ) (hi : i ≤ n+1) : P.sigma i = Q.sigma i := by
    cases i with
    | zero => exact P.initial.trans Q.initial.symm
    | succ j =>
      have hv := H.var j
      rw [ha j (Nat.le_of_succ_le_succ hi),← J.var] at hv
      nlinarith [P.hs (j+1),Q.hs (j+1)]
  intro i hi
  refine ⟨th i hi,?_,ha i hi,hs _ (Nat.succ_le_succ hi)⟩
  have hv : (P.pairs i).v = (Q.pairs i).v := by
    simp only [pairs,hs i (Nat.le_succ_of_le hi),hs (i+1) (Nat.succ_le_succ hi),ha i hi]
  have hh : (P.pairs i).u = (Q.pairs i).u := by
    rcases hi.eq_or_lt with rfl|hi
    · unfold total at hu
      rw [hv] at hu
      exact add_right_cancel hu
    · exact congrArg Pair.u (hp i hi)
  simp only [pairs,hs i (Nat.le_succ_of_le hi),hs (i+1) (Nat.succ_le_succ hi)] at hh
  exact mul_left_cancel₀ (div_pos (Q.hs _) (Q.hs _)).ne' hh

theorem drift_unique {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hr : a/b = c/d) (ht : a+b = c+d) (hp : 0 < a) : a = c ∧ b = d := by
  have hh := (div_eq_div_iff hb.ne' hd.ne').mp hr
  have he : (a+b)*d = (a+b)*b := by
    linarith only [hh,congrArg (fun x => x*b) ht]
  have hbd := mul_left_cancel₀ (_root_.add_pos hp hb).ne' he
  exact ⟨by linarith,hbd.symm⟩

assert_kernel_only segment_code
assert_kernel_only thermal_prefix
assert_kernel_only thermal_finite
assert_kernel_only drift_unique

assert_kernel_only symmetry
assert_kernel_only physical_samples
assert_kernel_only Thermal.product
assert_kernel_only Thermal.elapsed_identity
assert_kernel_only elapsed_unique
assert_kernel_only thermal_samples
end Physical
end TetraStereo.Engine.RingSaddle.Inverse
end
