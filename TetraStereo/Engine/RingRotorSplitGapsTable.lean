import TetraStereo.Engine.RingRotorSplitGapsRate

/-! # The two strict switch tables control the entire deterministic error -/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

/-- Exponents are maxima and *negative* minima, respectively. -/
structure Rates (L : ℕ → ℝ) (α : ℝ) (S : ℕ → ℕ → ℝ) (i j : ℕ → ℕ) (a p : ℝ) : Prop where
  dir : Rate L (fun n => direct α (S n) (i n) (j n)) a
  res : Rate L (fun n => resistance (S n) (i n) (j n)) p

def SwitchTable (up : Bool) (a b c p q r z : ℝ) :=
  if up then b < a ∧ a < c ∧ p < q ∧ r < q ∧ z = a+q
  else a < b ∧ c < b ∧ q < p ∧ p < r ∧ z = b+p

def SteadyTable (high : Bool) (a b p q z : ℝ) :=
  a+p < z ∧ (if high then q < p ∧ z < p+b else b < a ∧ z < q+a)

variable {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {u w k : ℕ → ℕ}
  {α a b c p q r l h z : ℝ} {up : Bool}

theorem SteadyTable.fast (ht : SteadyTable up a b p q z) (hL : Tendsto L atTop atTop)
    (x : Rates L α S (fun _ => 0) u a p) (y : Rates L α S u k b q) :
    ∃ l h : ℝ, l < z ∧ z < h ∧ ∀ d : ℝ,
      Fast L (fun n => quiet up α (S n) (u n) (k n) (l*L n) (h*L n+d)) := by
  obtain ⟨l,hl,hl'⟩ := exists_between ht.1
  have rl : Rate L (fun n => exp (2*(l*L n))) l := by simpa using Rate.scale hL l 0
  have hh := ht.2
  cases up <;> simp only [Bool.false_eq_true,↓reduceIte] at hh
  · obtain ⟨h,hh',hh''⟩ := exists_between hh.2
    refine ⟨l,h,hl',hh',fun d => ?_⟩
    simp only [quiet,steadyError,Bool.false_eq_true,↓reduceIte,add_div]
    exact (((x.res.div rl).mul x.dir).fast hL (by linarith)).add
      (((y.dir.div x.dir).fast hL (by linarith [hh.1])).add
        ((((Rate.scale hL h d).div y.res).div x.dir).fast hL (by linarith)) hL) hL
  · obtain ⟨h,hh',hh''⟩ := exists_between hh.2
    refine ⟨l,h,hl',hh',fun d => ?_⟩
    simp only [quiet,steadyError,↓reduceIte]
    exact (((y.res.div x.res).fast hL (by linarith [hh.1])).add
      ((((Rate.scale hL h d).div x.res).div y.dir).fast hL (by linarith)) hL).add
      ((x.dir.mul (x.res.div rl)).fast hL (by linarith)) hL

theorem SwitchTable.fast (ht : SwitchTable up a b c p q r z) (hL : Tendsto L atTop atTop)
    (x : Rates L α S (fun _ => 0) u a p) (y : Rates L α S u w b q)
    (t : Rates L α S w k c r) :
    ∃ l h : ℝ, l < z ∧ z < h ∧ ∀ d : ℝ,
      Fast L (fun n => bound up α (S n) (u n) (w n) (k n) (l*L n) (h*L n+d)) := by
  cases up <;> simp only [SwitchTable,Bool.false_eq_true,↓reduceIte] at ht <;>
    obtain ⟨h₁,h₂,h₃,h₄,rfl⟩ := ht
  · obtain ⟨l,hl,hl'⟩ := exists_between (show max (a+p) (b+q) < b+p by
      rw [max_lt_iff]; constructor <;> linarith)
    obtain ⟨hl₁,hl₂⟩ := max_lt_iff.mp hl
    obtain ⟨h,hh',hh⟩ := exists_between (show b+p < r+b by linarith)
    have rl : Rate L (fun n => exp (2*(l*L n))) l := by simpa using Rate.scale hL l 0
    refine ⟨l,h,hl',hh',fun d => ?_⟩
    simp only [bound,error,Bool.false_eq_true,↓reduceIte,add_div]
    exact ((((x.dir.div y.dir).fast hL (by linarith)).add
      ((x.dir.mul (x.res.div rl)).fast hL (by linarith)) hL).add
      (((t.dir.div y.dir).fast hL (by linarith)).add
        ((((Rate.scale hL h d).div t.res).div y.dir).fast hL (by linarith)) hL) hL).add
      (((y.res.div rl).mul y.dir).fast hL (by linarith)) hL
  · obtain ⟨l,hl,hl'⟩ := exists_between (show a+p < a+q by linarith)
    obtain ⟨h,hh',hh⟩ := exists_between (show a+q < q+c by linarith)
    have rl : Rate L (fun n => exp (2*(l*L n))) l := by simpa using Rate.scale hL l 0
    refine ⟨l,h,hl',hh',fun d => ?_⟩
    simp only [bound,error,↓reduceIte]
    exact (((y.dir.div x.dir).fast hL (by linarith)).add
      (((t.res.div y.res).fast hL (by linarith)).add
        ((((Rate.scale hL h d).div y.res).div t.dir).fast hL (by linarith)) hL) hL).add
      ((((x.res.div rl).mul x.dir).fast hL (by linarith)).add
        ((x.res.div y.res).fast hL (by linarith)) hL) hL

assert_kernel_only SteadyTable.fast
assert_kernel_only SwitchTable.fast

end TetraStereo.Engine.RingSaddle.Profile.Block
