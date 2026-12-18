import TetraStereo.Combinatorics.UniversalMolClarSupportCentral

/-! # A spectral gap from the magnetization layers

On an even number of sites every nonzero level has absolute value at
least two. The ladder commutator bounds those layers, and the central
estimate handles the remaining level.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {f g : Spin V → ℂ} {m : ℕ}

def strip (P : ℤ → Prop) (f : Spin V → ℂ) (x : Spin V) :=
  if P (level x) then f x else 0

def positive (f : Spin V → ℂ) := strip (fun i => i > 0) f
def negative (f : Spin V → ℂ) := strip (fun i => i < 0) f
def middle (f : Spin V → ℂ) := strip (fun i => i = 0) f

omit [DecidableEq V] in
theorem middle_stratum (f : Spin V → ℂ) : middle f ∈ stratum V 0 :=
  fun _ m => if_neg m

theorem ladder_strip (P : ℤ → Prop) (u : Bool) (f : Spin V → ℂ) (x : Spin V) :
    ladder u (strip P f) x =
      if P (level x + if u then 2 else -2) then ladder u f x else 0 := by
  rw [ladder_apply,ladder_apply]
  by_cases p : P (level x + if u then 2 else -2)
  · rw [if_pos p]
    apply sum_congr rfl
    intro i _
    by_cases n : x i = u <;> simp [strip,level_flip,n,p]
  · rw [if_neg p]
    apply sum_eq_zero
    intro i _
    by_cases n : x i = u <;> simp [strip,level_flip,n,p]

theorem split_ladder (u : Bool) (f : Spin V → ℂ) :
    mass (ladder u f) = mass (ladder u (positive f)) + mass (ladder u (negative f))
      + mass (ladder u (middle f)) := by
  simp only [mass,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [positive,negative,middle,ladder_strip,ladder_strip,ladder_strip]
  rcases lt_trichotomy (level x + if u then 2 else -2) 0 with t|t|t
  · simp [t,t.ne,not_lt_of_ge t.le]
  · simp [t]
  · simp [t,t.ne',not_lt_of_ge t.le]

theorem split_middle (f : Spin V → ℂ) (h : g ∈ stratum V 0) :
    mass (f-g) = mass (positive f) + mass (negative f) + mass (middle f - g) := by
  simp only [mass,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases lt_trichotomy (level x) 0 with t|t|t
  · simp [positive,negative,middle,strip,t,t.ne,not_lt_of_ge t.le,on_level h x t.ne]
  · simp [positive,negative,middle,strip,t]
  · simp [positive,negative,middle,strip,t,t.ne',not_lt_of_ge t.le,on_level h x t.ne']

theorem positive_gap (card : Fintype.card V = 2*m) (f : Spin V → ℂ) :
    2 * mass (positive f) ≤ mass (ladder true (positive f)) := by
  suffices e : 2 * mass (positive f) ≤
      mass (ladder true (positive f)) - mass (ladder false (positive f)) by
    linarith [mass_nonneg (ladder false (positive f))]
  rw [ladder_mass,mass,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases p : level x > 0
  · have t := level_jump card x
    have h : (2:ℝ) ≤ level x := by exact_mod_cast (show 2 ≤ level x by omega)
    exact mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg _)
  simp [positive,strip,p]

theorem negative_gap (card : Fintype.card V = 2*m) (f : Spin V → ℂ) :
    2 * mass (negative f) ≤ mass (ladder false (negative f)) := by
  suffices e : mass (ladder true (negative f)) - mass (ladder false (negative f)) ≤
      (-2) * mass (negative f) by
    linarith [mass_nonneg (ladder true (negative f))]
  rw [ladder_mass,mass,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases p : level x < 0
  · have t := level_jump card x
    have h : (level x : ℝ) ≤ -2 := by exact_mod_cast (show level x ≤ -2 by omega)
    exact mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg _)
  simp [negative,strip,p]

theorem ladder_gap (card : Fintype.card V = 2*m) (f : Spin V → ℂ) :
    ∃ g, Ground g ∧ 2 * mass (f-g) ≤ mass (ladder false f) + mass (ladder true f) ∧
      ∀ z, Ground z → pairing (f-g) z = 0 := by
  obtain ⟨g,ug,e,o⟩ := central_split (middle_stratum f)
  refine ⟨g,ug,?_,?_⟩
  · rw [split_middle f ug.central,split_ladder,split_ladder true]
    linarith [positive_gap card f,negative_gap card f,
      mass_nonneg (ladder true (negative f)),mass_nonneg (ladder false (positive f)),
      mass_nonneg (ladder true (middle f))]
  intro z hz
  rw [← o z hz]
  apply sum_congr rfl
  intro x _
  by_cases n : level x = 0
  · simp [middle,strip,n]
  · simp [on_level hz.central x n]

assert_kernel_only positive_gap
assert_kernel_only negative_gap
assert_kernel_only ladder_gap
end
end TetraStereo.Clar.Support
