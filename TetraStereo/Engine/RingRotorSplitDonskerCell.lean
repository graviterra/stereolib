import TetraStereo.Engine.RingRotorSplitDonskerUnion
import TetraStereo.Engine.RingRotorSplitWidthNodes

/-! # Coarse and fine cells on the same unit interval, without a divisibility hypothesis -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

theorem cell_inside {m n j k : ℕ} (hm : 0 < m) (hl : m+2 ≤ n/m)
    (t : Interval) (ha : t.val*m ∈ Icc (j:ℝ) (j+1))
    (hb : t.val*n ∈ Icc (k:ℝ) (k+1)) :
    j*(n/m)-1 ≤ k ∧ k+1 ≤ j*(n/m)-1+2*(n/m) := by
  have he : n = m*(n/m) + n%m := (Nat.div_add_mod n m).symm
  have hu := Nat.mod_lt n hm
  generalize n/m = l at *
  generalize n%m = r at *
  have he' : (n:ℝ) = m*(l:ℝ)+r := by exact_mod_cast he
  have hv : (j:ℝ)*l ≤ k+1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ha.1 (by positivity : 0 ≤ (l:ℝ))) ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith : (m:ℝ)*l ≤ n) t.2.1).trans hb.2
  have hw : (k:ℝ) ≤ (j+1:ℝ)*l+r := by
    apply hb.1.trans
    rw [he',mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right ha.2 (by positivity))
      (mul_le_of_le_one_left (by positivity) t.2.2)
  have hv' : j*l ≤ k+1 := by exact_mod_cast hv
  have hw' : k ≤ (j+1)*l+r := by exact_mod_cast hw
  rw [add_one_mul] at hw'
  omega

def ordinate (X : ℕ → Ω → ℝ) (v : ℝ) (n : ℕ) (ω : Ω) (k : ℕ) :=
  walk X k ω / √(n*v)

omit [MeasurableSpace Ω] in
theorem safe_ordinate {m n j k : ℕ} (hn : 0 < n) (hv : 0 < v)
    {ε : ℝ} {ω : Ω} (hg : ω ∉ bad X m n v ε) (hj : j < m)
    (hl : j*(n/m)-1 ≤ k) (hu : k ≤ j*(n/m)-1+2*(n/m)) :
    |ordinate X v n ω k - ordinate X v n ω (j*(n/m)-1)| ≤ ε := by
  let a := j*(n/m)-1
  have h : |walk (fun i => X (a+i)) (k-a) ω| ≤ ε*√(n*v) := by
    by_contra! h'
    apply hg
    refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,k-a,?_,h'⟩⟩
    unfold a
    omega
  have he : walk X k ω - walk X a ω = walk (fun i => X (a+i)) (k-a) ω := by
    have hs := Finset.sum_range_add (fun i => X i ω) a (k-a)
    rw [Nat.add_sub_of_le hl] at hs
    exact sub_eq_of_eq_add' hs
  have hp : 0 < √(n*v) := by positivity
  rw [ordinate,ordinate,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,he]
  exact h

assert_kernel_only safe_ordinate
end TetraStereo.Engine.RingSaddle.Width
