import TetraStereo.KernelOnly
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exact separation under bounded reading errors and arbitrary outliers

Every coordinate has its own nonnegative tolerance. Up to t readings can
violate it by any amount, with no requirement that the two explanations
of a common observation use the same outlier indices. At equality the
two closed tolerance intervals share their midpoint.
-/
namespace TetraStereo.Combinatorics.Universal.Noise
variable {ι : Type} [Fintype ι]

def Fits (t : ℕ) (w a z : ι → ℝ) : Prop :=
  (Finset.univ.filter fun i => w i < |a i - z i|).card ≤ t

def Far (t : ℕ) (w a b : ι → ℝ) : Prop :=
  2*t < (Finset.univ.filter fun i => 2*w i < |a i - b i|).card

private theorem midpoint {x y r : ℝ} (h : |x-y| ≤ 2*r) :
    |x - (x+y)/2| ≤ r ∧ |y - (x+y)/2| ≤ r := by
  obtain ⟨l,u⟩ := abs_le.mp h
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [l,u]

theorem overlap_iff (t : ℕ) (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∃ z, Fits t w a z ∧ Fits t w b z) ↔ ¬ Far t w a b := by
  classical
  let D := Finset.univ.filter fun i => 2*w i < |a i - b i|
  change _ ↔ ¬ 2*t < D.card
  rw [not_lt]
  constructor
  · rintro ⟨z,ha,hb⟩
    let A := Finset.univ.filter fun i => w i < |a i - z i|
    let B := Finset.univ.filter fun i => w i < |b i - z i|
    have sub : D ⊆ A ∪ B := by
      intro i hi
      have gt := (Finset.mem_filter.mp hi).2
      simp only [A,B,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      by_contra! small
      have bound := abs_sub_le (a i) (z i) (b i)
      rw [abs_sub_comm (z i) (b i)] at bound
      linarith only [small.1,small.2,gt,bound]
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le A B).trans
      ((Nat.add_le_add ha hb).trans_eq (two_mul t).symm))
  intro bound
  obtain ⟨S,sub,count⟩ := Finset.exists_subset_card_eq (min_le_right t D.card)
  have left : S.card ≤ t := count.trans_le (min_le_left _ _)
  have right : (D \ S).card ≤ t := by
    rw [Finset.card_sdiff_of_subset sub,count]
    omega
  let z := fun i => if i ∈ S then b i else if i ∈ D then a i else (a i+b i)/2
  have outside (i : ι) (h : i ∉ D) : |a i - z i| ≤ w i ∧ |b i - z i| ≤ w i := by
    have le : |a i - b i| ≤ 2*w i :=
      le_of_not_gt fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_univ i,e⟩)
    simp only [z,if_neg (mt (@sub i) h),if_neg h]
    exact midpoint le
  refine ⟨z,(Finset.card_le_card ?_).trans left,(Finset.card_le_card ?_).trans right⟩
  · intro i hi
    have gt := (Finset.mem_filter.mp hi).2
    by_contra h
    by_cases d : i ∈ D
    · simp only [z,if_neg h,if_pos d,sub_self,abs_zero] at gt
      exact (hw i).not_gt gt
    exact (outside i d).1.not_gt gt
  intro i hi
  have gt := (Finset.mem_filter.mp hi).2
  refine Finset.mem_sdiff.mpr ⟨of_not_not fun d => (outside i d).2.not_gt gt,?_⟩
  intro s
  simp only [z,if_pos s,sub_self,abs_zero] at gt
  exact (hw i).not_gt gt

theorem decode_iff (t : ℕ) (w : ι → ℝ) (A B : Set (ι → ℝ)) (hw : ∀ i, 0 ≤ w i) :
    (∃ d : (ι → ℝ) → Bool,
      (∀ a ∈ A, ∀ z, Fits t w a z → d z = true) ∧
      (∀ b ∈ B, ∀ z, Fits t w b z → d z = false)) ↔
    ∀ a ∈ A, ∀ b ∈ B, Far t w a b := by
  classical
  constructor
  · rintro ⟨d,yes,no⟩ a ha b hb
    by_contra near
    obtain ⟨z,p,q⟩ := (overlap_iff t w a b hw).mpr near
    exact Bool.false_ne_true ((no b hb z q).symm.trans (yes a ha z p))
  intro sep
  refine ⟨fun z => decide (∃ a ∈ A, Fits t w a z),?_,?_⟩
  · exact fun a ha z p => decide_eq_true ⟨a,ha,p⟩
  intro b hb z q
  apply decide_eq_false
  rintro ⟨a,ha,p⟩
  exact ((overlap_iff t w a b hw).mp ⟨z,p,q⟩) (sep a ha b hb)

assert_kernel_only overlap_iff
assert_kernel_only decode_iff
end TetraStereo.Combinatorics.Universal.Noise
