import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import TetraStereo.KernelOnly

/-! # Repeated readings on twelve arms

The four equations have a diagonal final block with entries 2,1,1,2.
The first eight signs therefore determine all remaining arms. A finite
check on the first eight gives exactly eight rows up to global reversal.
Integer assignments with both port entries zero have unrestricted
differences on the remaining three pairs.
-/

namespace TetraStereo.Combinatorics.ContactRepeat

abbrev Arms := Fin 12 → ℤ

def mask : Fin 12 → ℕ := ![132,46,108,198,156,80,250,10,228,160,54,136]

def pm (b : Bool) : ℤ := if b then -1 else 1

/-- A set bit at index x means a negative arm before reversal. -/
def row (x : Fin 8) (r : Bool) (i : Fin 12) : ℤ :=
  pm r * (if (mask i / 2^x.val) % 2 = 1 then -1 else 1)

def Sign (s : ℤ) : Prop := s = 1 ∨ s = -1

def Equations (s : Arms) : Prop :=
  -2*s 0 - s 2 + s 4 - s 6 + s 7 + 2*s 8 = 0 ∧
  -2*s 0 + s 3 + s 4 - s 6 + s 9 = 0 ∧
  -2*s 1 + s 2 - s 5 + s 7 + s 10 = 0 ∧
  -2*s 0 + 2*s 1 - s 2 + s 3 + s 5 - s 6 - 2*s 7 + 2*s 11 = 0

def Solution (s : Arms) : Prop := (∀ i, Sign (s i)) ∧ Equations s

instance (s : Arms) : Decidable (Solution s) := by
  unfold Solution Equations Sign
  infer_instance

theorem row_solution : ∀ x r, Solution (row x r) := by decide +kernel

def reading (s : Arms) (i j : Fin 12) : ℕ := if s i = s j then 0 else 1

theorem readings : ∀ (x : Fin 8) (r : Bool),
    reading (row x r) 0 1 = x.val % 2 ∧ reading (row x r) 2 3 = x.val % 2 ∧
    reading (row x r) 4 5 = (x.val / 2) % 2 ∧
    reading (row x r) 6 7 = (x.val / 4) % 2 := by decide +kernel

private def front (s : Arms) : List ℤ := [s 0,s 1,s 2,s 3,s 4,s 5,s 6,s 7]

/-- The final block has no kernel, even over arbitrary integer assignments. -/
private theorem determined {s t : Arms} (hs : Equations s) (ht : Equations t)
    (eq : front s = front t) : s = t := by
  simp only [front,List.cons.injEq,and_true] at eq
  unfold Equations at hs ht
  funext i
  obtain ⟨a,b,c,d,e,f,g,h⟩ := eq
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h
  · exact (show s 8 = t 8 by omega)
  · exact (show s 9 = t 9 by omega)
  · exact (show s 10 = t 10 by omega)
  · exact (show s 11 = t 11 by omega)

private def feasible (a b c d e f g h : ℤ) : Prop :=
  ((-2*a - c + e - g + h = 2) ∨ (-2*a - c + e - g + h = -2)) ∧
  Sign (-2*a + d + e - g) ∧ Sign (-2*b + c - f + h) ∧
  ((-2*a + 2*b - c + d + f - g - 2*h = 2) ∨ (-2*a + 2*b - c + d + f - g - 2*h = -2))

private instance (a b c d e f g h : ℤ) : Decidable (feasible a b c d e f g h) := by
  unfold feasible Sign
  infer_instance

private theorem test {s : Arms} (ok : Solution s) :
    feasible (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) := by
  obtain ⟨sign,eq⟩ := ok
  have i := sign 8
  have j := sign 9
  have k := sign 10
  have l := sign 11
  unfold Sign at i j k l
  unfold Equations at eq
  unfold feasible Sign
  omega

private theorem table : ∀ a b c d e f g h : Bool,
    feasible (pm a) (pm b) (pm c) (pm d) (pm e) (pm f) (pm g) (pm h) →
    ∃ x r, [pm a,pm b,pm c,pm d,pm e,pm f,pm g,pm h] = front (row x r) := by
  decide +kernel

private theorem boolean {s : ℤ} (h : Sign s) : ∃ a, s = pm a := by
  rcases h with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem classified {s : Arms} (ok : Solution s) : ∃ x r, s = row x r := by
  obtain ⟨a,ha⟩ := boolean (ok.1 0)
  obtain ⟨b,hb⟩ := boolean (ok.1 1)
  obtain ⟨c,hc⟩ := boolean (ok.1 2)
  obtain ⟨d,hd⟩ := boolean (ok.1 3)
  obtain ⟨e,he⟩ := boolean (ok.1 4)
  obtain ⟨f,hf⟩ := boolean (ok.1 5)
  obtain ⟨g,hg⟩ := boolean (ok.1 6)
  obtain ⟨h,hh⟩ := boolean (ok.1 7)
  have valid := test ok
  rw [ha,hb,hc,hd,he,hf,hg,hh] at valid
  obtain ⟨x,r,matchFront⟩ := table a b c d e f g h valid
  refine ⟨x,r,determined ok.2 (row_solution x r).2 ?_⟩
  rw [front,ha,hb,hc,hd,he,hf,hg,hh,matchFront]

private theorem distinct : ∀ x r y t, front (row x r) = front (row y t) →
    x = y ∧ r = t := by decide +kernel

theorem solution_iff (s : Arms) : Solution s ↔ ∃! p : Fin 8 × Bool, s = row p.1 p.2 := by
  constructor
  · intro ok
    obtain ⟨x,r,rfl⟩ := classified ok
    refine ⟨(x,r),rfl,?_⟩
    rintro ⟨y,t⟩ eq
    obtain ⟨h,k⟩ := distinct y t x r (congrArg front eq.symm)
    exact Prod.ext h k
  · rintro ⟨p,rfl,_⟩
    exact row_solution _ _

/-- An integral right inverse for the three pair differences, with
both arms of the first pair fixed at zero. -/
def lift (v w t : ℤ) : Arms :=
  ![0,0,0,-v,t,t-w,t-v-w,-v-w,0,-w,t+v,-v-w]

theorem lift_exact (v w t : ℤ) :
    let s := lift v w t
    Equations s ∧ s 0 = 0 ∧ s 1 = 0 ∧ s 2 - s 3 = v ∧ s 4 - s 5 = w ∧ s 6 - s 7 = t := by
  simp [Equations,lift]
  omega

theorem full_shadow (v w t : ℤ) :
    ∃ s : Arms, Equations s ∧ s 0 = 0 ∧ s 1 = 0 ∧
      (s 2 + s 3) % 2 = v % 2 ∧ (s 4 + s 5) % 2 = w % 2 ∧ (s 6 + s 7) % 2 = t % 2 := by
  obtain ⟨ok,a,b,c,d,e⟩ := lift_exact v w t
  exact ⟨lift v w t,ok,a,b,by omega,by omega,by omega⟩

assert_kernel_only TetraStereo.Combinatorics.ContactRepeat.row_solution
assert_kernel_only TetraStereo.Combinatorics.ContactRepeat.readings
assert_kernel_only TetraStereo.Combinatorics.ContactRepeat.classified
assert_kernel_only TetraStereo.Combinatorics.ContactRepeat.solution_iff
assert_kernel_only TetraStereo.Combinatorics.ContactRepeat.lift_exact
assert_kernel_only TetraStereo.Combinatorics.ContactRepeat.full_shadow

end TetraStereo.Combinatorics.ContactRepeat
