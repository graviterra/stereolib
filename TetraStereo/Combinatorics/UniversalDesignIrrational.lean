import TetraStereo.Combinatorics.UniversalDesignIrrationalBands
import Mathlib.NumberTheory.Real.Irrational

/-!
# An exact hand table forcing an irrational shared length

The unknown length AY, in units of AB, is positive and shared by all
eight requests. Each accepted request may have its own real drawing.
Already one feasible word and two infeasible words identify the length.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Design

variable {s : ℝ} {b : Word}

private theorem bounds (hs : 0 < s) (ht : s < 3) (i : Fin 3) :
    0 < lengths s i ∧ 1 < 4 - lengths s i := by
  fin_cases i <;> norm_num [lengths]
  constructor <;> linarith only [hs,ht]

theorem marked_iff :
    (∃ p, Marked s b p) ↔ 0 < s ∧ s < 3 ∧ Separates (lengths s) b := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨hs,ht⟩ := h.range
    have eq : (fun i => decide (0 < orient (p ∘ cell i))) = b := by
      funext i
      have sign := (h.2 i).2
      cases e : b i <;> simp [Hand,e] at sign ⊢
      · exact sign.le
      exact sign
    refine ⟨hs,ht,?_⟩
    rw [← eq]
    exact separates_of_injective (by norm_num : (0:ℝ) < 1)
      (fun i => (bounds hs ht i).1) (fun i => (h.2 i).1) h.1
  rintro ⟨hs,ht,sep⟩
  have pos := fun i => (bounds hs ht i).1
  have upper := fun i => (bounds hs ht i).2
  obtain ⟨p,inj,h⟩ := marked_distinct (by norm_num : (0:ℝ) < 1) pos
    (fun i => (upper i).le) (fun i _ _ _ => upper i) sep
  refine ⟨p,inj,fun i => ⟨(h i).1,?_⟩⟩
  have ne : orient (p ∘ cell i) ≠ 0 :=
    mt ((h i).1.flat_iff (by norm_num) (pos i)).mp (upper i).ne
  have weak := (h i).2
  unfold Hand
  split at weak
  · rename_i e
    simpa [e] using lt_of_le_of_ne weak ne.symm
  rename_i e
  simpa [e] using lt_of_le_of_ne weak ne

theorem separates_iff :
    Separates (lengths s) b ↔
      (s = 1 → b 0 ≠ b 2) ∧ (s = 25/9 → b 1 ≠ b 2) := by
  constructor
  · exact fun h => ⟨fun e => h 0 2 (by decide) e.symm,
      fun e => h 1 2 (by decide) e.symm⟩
  rintro ⟨x,q⟩ i j ne eq
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | exact x eq.symm
    | exact q eq.symm
    | exact (x eq).symm
    | exact (q eq).symm
    | norm_num [lengths] at eq

/-- Every word at every squared length, including collisions and strict endpoints. -/
theorem table (s : ℝ) (b : Word) :
    Admits s b ↔ 0 < s ∧ s < 3 ∧
      ((s = 1 → b 0 ≠ b 2) ∧ (s = 25/9 → b 1 ≠ b 2)) ∧
      (b 0 = b 2 ∨ s < 1/3) ∧
      (b 1 = b 2 ∨ s < 289/2187 ∨ 1/3 < s) := by
  constructor
  · rintro ⟨p,h,a,c⟩
    obtain ⟨hs,ht,sep⟩ := marked_iff.mp ⟨p,h⟩
    exact ⟨hs,ht,separates_iff.mp sep,h.first.mp a,h.second.mp c⟩
  rintro ⟨hs,ht,sep,a,c⟩
  obtain ⟨p,h⟩ := (marked_iff (s := s) (b := b)).mpr ⟨hs,ht,separates_iff.mpr sep⟩
  exact ⟨p,h,h.first.mpr a,h.second.mpr c⟩

def Uniform (b : Word) := b 0 = b 2 ∧ b 1 = b 2

theorem at_target (b : Word) : Admits (1/3) b ↔ Uniform b := by
  rw [table]
  norm_num [Uniform]

def reference : Word := fun _ => true
def flipX : Word := ![false,true,true]
def flipQ : Word := ![true,false,true]

/-- Even the three indicated entries determine the squared length. -/
theorem three_rows (s : ℝ) :
    Admits s reference ∧ ¬ Admits s flipX ∧ ¬ Admits s flipQ ↔ s = 1/3 := by
  constructor
  · rintro ⟨yes,a,c⟩
    obtain ⟨hs,ht,⟨x,q⟩,_⟩ := (table s reference).mp yes
    have nx : s ≠ 1 := fun e => x e rfl
    have nq : s ≠ 25/9 := fun e => q e rfl
    have sep (b : Word) : (s = 1 → b 0 ≠ b 2) ∧ (s = 25/9 → b 1 ≠ b 2) :=
      ⟨fun e => (nx e).elim,fun e => (nq e).elim⟩
    rcases lt_trichotomy s (1/3) with h|h|h
    · exact (a ((table s flipX).mpr ⟨hs,ht,sep _,Or.inr h,Or.inl rfl⟩)).elim
    · exact h
    exact (c ((table s flipQ).mpr ⟨hs,ht,sep _,Or.inl rfl,Or.inr (Or.inr h)⟩)).elim
  rintro rfl
  norm_num [at_target,Uniform,reference,flipX,flipQ]

theorem uniform_only (s : ℝ) :
    (∀ b, Admits s b ↔ Uniform b) ↔ s = 1/3 := by
  constructor
  · intro h
    rw [← three_rows]
    norm_num [h,Uniform,reference,flipX,flipQ]
  rintro rfl
  exact at_target

def Matches (r : ℝ) : Prop := 0 < r ∧ ∀ b, Admits (r^2) b ↔ Uniform b

theorem inverse (r : ℝ) : Matches r ↔ r = Real.sqrt (1/3) := by
  rw [Matches,uniform_only]
  constructor
  · rintro ⟨hr,eq⟩
    rw [← eq,Real.sqrt_sq hr.le]
  rintro rfl
  exact ⟨by positivity,Real.sq_sqrt (by norm_num)⟩

theorem irrational {r : ℝ} (h : Matches r) : Irrational r := by
  rw [(inverse r).mp h,one_div,Real.sqrt_inv]
  exact (show Irrational (Real.sqrt 3) by simpa using Nat.prime_three.irrational_sqrt).inv

theorem no_rational (r : ℚ) : ¬ Matches r :=
  fun h => (irrational h).ne_rat r rfl

assert_kernel_only marked_iff
assert_kernel_only separates_iff
assert_kernel_only table
assert_kernel_only at_target
assert_kernel_only three_rows
assert_kernel_only uniform_only
assert_kernel_only inverse
assert_kernel_only irrational
assert_kernel_only no_rational

end TetraStereo.Combinatorics.Universal.Flip.Fan.Design
