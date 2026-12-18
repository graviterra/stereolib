import TetraStereo.Combinatorics.UniversalMolClarXYZCommonPhase

/-! # For any two drawings only six nonzero rows occur on their span -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}

abbrev Report := ℝ → ℝ → ℝ → ℝ → ℝ

def evaluate (f : Report) (a b r s : ℝ) :=
  (a - |r| - |s|) * f 1 0 0 0 + (b - |r| - |s|) * f 0 1 0 0 +
  ((|r| + r)/2) * f 1 1 1 0 + ((|r| - r)/2) * f 1 1 (-1) 0 +
  ((|s| + s)/2) * f 1 1 0 1 + ((|s| - s)/2) * f 1 1 0 (-1)

theorem six_values (f : Report) (zero : f 0 0 0 0 = 0) {a b r s w : ℝ}
    (p : a = 0 ∨ a = w) (q : b = 0 ∨ b = w) (h : r = 0 ∨ s = 0)
    (t : |r| + |s| = 0 → a = 0 ∨ b = 0)
    (l : |r| + |s| ≠ 0 → a = w ∧ b = w ∧ |r| + |s| = w) (e : 0 < w) :
    w * f (a/w) (b/w) (r/w) (s/w) = evaluate f a b r s := by
  unfold evaluate
  by_cases m : |r| + |s| = 0
  · have z : r = 0 := abs_eq_zero.mp (by linarith [abs_nonneg r,abs_nonneg s])
    have y : s = 0 := abs_eq_zero.mp (by linarith [abs_nonneg r,abs_nonneg s])
    rcases t m with x|x
    · rcases q with g|g <;> simp [z,y,x,g,zero,e.ne']
    rcases p with g|g <;> simp [z,y,x,g,zero,e.ne']
  obtain ⟨a',b',k⟩ := l m
  have t' (x : ℝ) (h : |x| = w) : x = w ∨ x = -w := by
    rcases le_total 0 x with g|g
    · exact .inl ((abs_of_nonneg g).symm.trans h)
    exact .inr (by rw [abs_of_nonpos g] at h;linarith)
  rcases h with r'|s'
  · simp only [r',abs_zero,zero_add] at k
    rcases t' s k with u|u <;>
      simp [r',a',b',u,e.ne',abs_of_pos e]
  simp only [s',abs_zero,add_zero] at k
  rcases t' r k with u|u <;>
    simp [s',a',b',u,e.ne',abs_of_pos e]

assert_kernel_only six_values
end
end TetraStereo.Clar.XYZ
