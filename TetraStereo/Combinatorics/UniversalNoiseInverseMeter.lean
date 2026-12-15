import TetraStereo.Combinatorics.UniversalNoiseInverseMeterRank
import TetraStereo.Combinatorics.UniversalNoiseInverseFit

/-!
# Exact inverse codes in a fixed number of rational operations

The output is the pair of real algebraic root codes (D,T), in that
order. The same sum of the three readings feeds both constructions.
Each rational leaf, arithmetic operation, comparison, rank selection,
list cell, empty list, pairing and bind costs one step in the eager
arithmetic RAM. This measures construction of the exact codes. It
excludes bit complexity, root approximation and coordinate rendering.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
open Cell HexagonCage.Runtime

private def timesQ (a b : ℚ) := (unitOp a).both (unitOp b) (· * ·)
private def node (a : Meter ℚ) (xs : Meter (List ℚ)) := a.both xs List.cons

private def indexM (a b : Meter ℚ) (same diff : ℕ) :=
  (a.both b (fun x y => decide (x = y))).localOp (fun e => if e then same else diff)

def levelCodeM (s p : ℚ) : Meter RootCode :=
  let cs := node (unitOp p) (node (timesQ (-2) s) (node (unitOp 3) (unitOp [])))
  cs.both (indexM (timesQ s s) (timesQ 3 p) 0 1) Prod.mk

def gramCodeM (s p : ℚ) : Meter RootCode :=
  let cs := node ((unitOp p).localOp Neg.neg)
    (node (unitOp 0) (node (unitOp s) (node (unitOp 2) (unitOp []))))
  let cube := (timesQ s s).both (unitOp s) (· * ·)
  cs.both (indexM cube (timesQ 27 p) 1 2) Prod.mk

def inverseM (a b c : ℚ) : Meter (RootCode × RootCode) :=
  let sum := ((unitOp a).both (unitOp b) (· + ·)).both (unitOp c) (· + ·)
  let pairSum := ((timesQ a b).both (timesQ b c) (· + ·)).both (timesQ c a) (· + ·)
  let product := (timesQ a b).both (unitOp c) (· * ·)
  sum.next fun s =>
    (pairSum.next (levelCodeM s)).both (product.next (gramCodeM s)) Prod.mk

theorem levelCodeM_steps (s p : ℚ) : (levelCodeM s p).steps = 18 := rfl
theorem gramCodeM_steps (s p : ℚ) : (gramCodeM s p).steps = 21 := rfl
theorem inverseM_steps (a b c : ℚ) : (inverseM a b c).steps = 64 := rfl

@[simp] theorem levelCodeM_out (s p : ℚ) : (levelCodeM s p).out = levelCode s p := by
  simp [levelCodeM,node,timesQ,indexM,Meter.both,Meter.localOp,unitOp,levelCode,pow_two]

@[simp] theorem gramCodeM_out (s p : ℚ) : (gramCodeM s p).out = gramCode s p := by
  simp [gramCodeM,node,timesQ,indexM,Meter.both,Meter.localOp,unitOp,gramCode,pow_succ]

@[simp] theorem inverseM_out (a b c : ℚ) :
    (inverseM a b c).out =
      (levelCode (a+b+c) (a*b+b*c+c*a),gramCode (a+b+c) (a*b*c)) := by
  simp only [inverseM,Meter.next,Meter.both,timesQ,unitOp,levelCodeM_out,gramCodeM_out]

theorem gram_cap {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) (g : gram a b c t = a*b*c) : 6*t ≤ a+b+c := by
  have ge : 0 ≤ (a+b+c)^3-27*(a*b*c) := by
    rw [show (a+b+c)^3-27*(a*b*c) =
      ((a+b-2*c)^2*(4*(a+b)+c)+27*(a-b)^2*c)/4 by ring]
    positivity
  have eq : (a+b+c)^3-27*(a*b*c) = (a+b+c-6*t)*(a+b+c+3*t)^2 := by
    unfold gram at g
    linear_combination 27*g
  rw [eq] at ge
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ge (by positivity))

variable {a b c : ℚ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ)) (hc : 0 < (c:ℝ))
include ha hb hc

theorem inverseM_level :
    Represents (inverseM a b c).out.1 (level a b c) := by
  rw [inverseM_out]
  apply levelCode_spec
  · push_cast
    positivity
  · push_cast
    unfold level
    linarith only [show 0 ≤ spread a b c from Real.sqrt_nonneg _]
  push_cast
  have eq := level_line a b c
  dsimp only at eq
  linarith only [eq]

theorem inverseM_gram {t : ℝ} :
    Represents (inverseM a b c).out.2 t ↔ 0 < t ∧ gram a b c t = (a:ℝ)*b*c := by
  have hit (u : ℝ) (hu : 0 < u) (g : gram a b c u = (a:ℝ)*b*c) :
      Represents (inverseM a b c).out.2 u := by
    rw [inverseM_out]
    apply gramCode_spec _ _ hu
    · push_cast
      exact gram_cap ha hb hc hu g
    push_cast
    exact g
  constructor
  · intro rep
    obtain ⟨u,hu,_,g⟩ := gram_root ha hb hc
    rw [rep.unique (hit u hu g)]
    exact ⟨hu,g⟩
  exact fun h => hit _ h.1 h.2

theorem inverseM_spec :
    let m := inverseM a b c
    let d := level a b c
    Represents m.out.1 d ∧ (∃ t, Represents m.out.2 t ∧ 0 < t ∧ t ≤ ((a:ℝ)+b+c)/6 ∧
      gram a b c t = (a:ℝ)*b*c ∧ 2*t ≤ d ∧
      FitsRing ![(a:ℝ),b,c] ((d-t)/2) ((d+t)/(d-t))) ∧ m.steps = 64 := by
  obtain ⟨t,ht,le,g⟩ := gram_root ha hb hc
  have pos : ∀ i, 0 < ![(a:ℝ),b,c] i := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    exact hc
  exact ⟨inverseM_level ha hb hc,⟨t,(inverseM_gram ha hb hc).mpr ⟨ht,g⟩,ht,
    by linarith only [gram_cap ha hb hc ht g],g,le,invert pos ht le g⟩,inverseM_steps _ _ _⟩

assert_kernel_only levelCodeM_steps
assert_kernel_only gramCodeM_steps
assert_kernel_only inverseM_steps
assert_kernel_only levelCodeM_out
assert_kernel_only gramCodeM_out
assert_kernel_only inverseM_out
assert_kernel_only gram_cap
assert_kernel_only inverseM_level
assert_kernel_only inverseM_gram
assert_kernel_only inverseM_spec

-- A repeated root changes each index. For a nonsymmetric triple the
-- quadratic and cubic instead have two and three distinct real roots.
#guard (inverseM 1 1 1).out == (([3,-6,3],0),([-1,0,3,2],1))
#guard (inverseM 1 2 3).out == (([11,-12,3],1),([-6,0,6,2],2))
#guard (inverseM (1/3) (2/3) 1).steps == 64
end TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
