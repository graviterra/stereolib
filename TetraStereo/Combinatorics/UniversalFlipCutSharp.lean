import TetraStereo.Combinatorics.UniversalFlipCutVariance

/-!
# Every cut test is necessary

The construction uses a symmetric box with zero diagonal and the same
strictly positive width at every off-diagonal entry. All of its corners
are positive semidefinite on balanced vectors. Among the cuts there is
one prescribed singular bipartition, up to interchange of sides.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

variable {I : Type*} [Fintype I]

namespace CutTest

noncomputable section

variable [DecidableEq I]

def offset (a : I → ℝ) (i : I) : ℝ := (∑ k, a k) / a i - 1

def upper (a : I → ℝ) (c : I → Bool) (i j : I) : ℝ :=
  if i = j then 0 else offset a i + offset a j + bit (c i) * bit (c j) + 1

def lower (a : I → ℝ) (c : I → Bool) (i j : I) : ℝ :=
  if i = j then 0 else offset a i + offset a j + bit (c i) * bit (c j) - 1

theorem width (a : I → ℝ) (c : I → Bool) (i j : I) (ne : i ≠ j) :
    upper a c i j - lower a c i j = 2 := by
  simp only [upper,lower,ne,↓reduceIte]
  ring

theorem order (a : I → ℝ) (c : I → Bool) (i j : I) : lower a c i j ≤ upper a c i j := by
  by_cases h : i = j
  · simp [upper,lower,h]
  linarith only [width a c i j h]

theorem lower_nonneg (a : I → ℝ) (ha : ∀ i, 0 < a i) (c : I → Bool) (i j : I) :
    0 ≤ lower a c i j := by
  by_cases e : i = j
  · simp [lower,e]
  have le : a i + a j ≤ ∑ k, a k := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset I)) (f := a) (fun k _ _ => (ha k).le)
    simpa [e] using h
  have bound : 4 ≤ (∑ k, a k) / a i + (∑ k, a k) / a j := by
    have p := ha i
    have q := ha j
    field_simp
    nlinarith only [sq_nonneg (a i-a j),mul_le_mul_of_nonneg_right le (add_pos p q).le]
  simp only [lower,e,↓reduceIte,offset]
  cases c i <;> cases c j <;> simp [bit] <;> linarith only [bound]

theorem corner (a : I → ℝ) (c d : I → Bool) (i j : I) :
    cut (lower a c) (upper a c) d i j =
      offset a i + offset a j + bit (c i) * bit (c j) + bit (d i) * bit (d j) -
      (if j = i then 2 * ((∑ k, a k) / a i) else 0) := by
  by_cases h : i = j
  · subst j
    cases c i <;> cases h₂ : d i <;> simp [cut,upper,offset,h₂,bit] <;> ring
  cases h₁ : d i <;> cases h₂ : d j <;>
    simp [cut,upper,lower,h,Ne.symm h,h₁,h₂,bit,sub_eq_add_neg]

omit [DecidableEq I] in
private theorem cancel (w r : I → ℝ) (hz : ∑ i, w i = 0) :
    ∑ i, ∑ j, w i * w j * r i = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_mul,← Finset.mul_sum,hz,mul_zero,zero_mul]

omit [DecidableEq I] in
private theorem cancel' (w r : I → ℝ) (hz : ∑ i, w i = 0) :
    ∑ i, ∑ j, w i * w j * r j = 0 := by
  rw [Finset.sum_comm]
  simpa only [mul_comm (w _) (w _)] using cancel w r hz

omit [DecidableEq I] in
private theorem square (w r : I → ℝ) :
    ∑ i, ∑ j, w i * w j * (r i * r j) = (∑ i, w i * r i)^2 := by
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem diagonal (w a : I → ℝ) :
    ∑ i, ∑ j, w i * w j * (if j = i then 2 * ((∑ k, a k) / a i) else 0) =
      2 * (∑ k, a k) * ∑ i, w i ^ 2 / a i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  ring

theorem corner_form (a : I → ℝ) (c d : I → Bool) (w : I → ℝ) (hz : ∑ i, w i = 0) :
    form (cut (lower a c) (upper a c) d) w = variance a c w + variance a d w := by
  simp only [form,corner,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [cancel w _ hz,cancel' w _ hz,square w (fun i => bit (c i)),
    square w (fun i => bit (d i)),diagonal]
  unfold variance
  ring

end

end CutTest

open CutTest

/-- Each prescribed split fails by itself, up to its complement,
even with symmetric, hollow, nonnegative bounds and uniform width.
Every matrix in this box is positive semidefinite on balanced vectors. -/
theorem cut_irredundant (c : I → Bool) (hc : Split c) :
    ∃ lo hi : I → I → ℝ,
      (∀ i, lo i i = 0 ∧ hi i i = 0) ∧
      (∀ i j, lo i j = lo j i ∧ hi i j = hi j i) ∧
      (∀ i j, 0 ≤ lo i j ∧ lo i j ≤ hi i j) ∧
      (∀ i j, i ≠ j → hi i j - lo i j = 2) ∧
      (∀ s, Box lo hi s → PSD s) ∧
      (∀ d, ¬ PD (cut lo hi d) ↔ d = c ∨ d = fun i => !(c i)) := by
  classical
  let a := mass c
  have ha := mass_pos c hc
  obtain ⟨i,j,ne⟩ := hc
  have p : 0 < ∑ k, a k := Finset.sum_pos' (fun k _ => (ha k).le)
    ⟨i,Finset.mem_univ _,ha i⟩
  refine ⟨lower a c,upper a c,fun i => by simp [lower,upper],?_,
    fun i j => ⟨lower_nonneg a ha c i j,order a c i j⟩,width a c,?_,?_⟩
  · intro i j
    by_cases e : i = j
    · simp [e]
    simp [lower,upper,e,Ne.symm e,add_comm (offset a i) (offset a j),
      mul_comm (bit (c i)) (bit (c j))]
  · apply (cut_iff_weak _ _ (order a c)).mp
    intro d _ w hz
    rw [corner_form a c d w hz]
    exact add_nonneg (variance_nonneg a ha p c w) (variance_nonneg a ha p d w)
  have bad : ¬ PD (cut (lower a c) (upper a c) c) := by
    intro pd
    have nw : direction a c ≠ 0 := by
      intro eq
      have e : a i * bit (c i) = 0 := congrFun eq i
      cases h : c i <;> simp [h,bit,(show a i ≠ 0 from (ha i).ne')] at e
    have pos := pd _ (direction_balanced c) nw
    rw [corner_form _ _ _ _ (direction_balanced c),variance_direction a ha c] at pos
    exact lt_irrefl _ (by simpa only [zero_add] using pos : (0:ℝ) < 0)
  intro d
  constructor
  · intro h
    by_contra! nh
    apply h
    intro w hz nw
    rw [corner_form _ _ _ _ hz]
    exact variance_pair_pos a ha p c d nh.1 nh.2 w nw
  rintro (rfl|rfl)
  · exact bad
  rw [cut_compl]
  exact bad

assert_kernel_only cut_irredundant

end TetraStereo.Combinatorics.Universal.Flip
