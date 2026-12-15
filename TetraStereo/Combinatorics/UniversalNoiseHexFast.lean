import TetraStereo.Combinatorics.UniversalNoiseHexModel
import TetraStereo.Combinatorics.UniversalNoiseHexScale

/-!
# Fixed-size rational decisions for an ideal six-cycle

The image test decides actual spatial realizability of three exact
opposite squared spans for q > 1. In the open range 1 < q < 3 the
remaining tests decide whether two families can be distinguished for
every admissible report. Strict inequalities exclude first contact.

Costs are for eager evaluation of fixed expressions in the arithmetic
RAM, including leaves. Exact rational arithmetic has unit cost here,
independent of bit length. No real square root is evaluated at run time.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonCage.Runtime Work

def imageM (q a b c : ℚ) : Meter Bool :=
  Work.checkM (reportQ ![a,b,c] q)
    (imageF (.var (.inr ())) (.var (.inl 0)) (.var (.inl 1)) (.var (.inl 2)))

theorem imageM_steps (q a b c : ℚ) : (imageM q a b c).steps = 227 := by
  rw [imageM,Work.checkM_steps]
  rfl

theorem imageM_iff (q a b c : ℚ) (lo : 1 < (q:ℝ)) :
    (imageM q a b c).out = true ↔ ∃ p, Cycle q p ∧ obs p = ![(a:ℝ),b,c] := by
  rw [imageM,Work.checkM_out,Formula.check_iff,imageF_iff]
  exact feasible_iff lo ![(a:ℝ),b,c]

def calibratedM (q e : ℚ) : Meter Bool :=
  let x : Expr (Fin 2) := .var 0
  let y : Expr (Fin 2) := .var 1
  Work.checkM ![q,e] (.lt (y*(y+x)) (x*(3-x)))

def offsetM (q e : ℚ) : Meter Bool :=
  let x : Expr (Fin 2) := .var 0
  let y : Expr (Fin 2) := .var 1
  Work.checkM ![q,e] (.lt (4*y) (x*(3-x)))

/-- Convert a relative factor into the additive comparison parameter. -/
def equivalentM (q h : ℚ) : Meter ℚ :=
  let x : Expr (Fin 2) := .var 0
  let y : Expr (Fin 2) := .var 1
  let v := y*y
  (evalQM ![q,h] ((x+1)*(v-1))).both (evalQM ![q,h] (2*v+1)) (· / ·)

def relativeM (q h : ℚ) : Meter Bool := (equivalentM q h).next (calibratedM q)

theorem calibratedM_steps (q e : ℚ) : (calibratedM q e).steps = 11 := by
  rw [calibratedM,Work.checkM_steps]
  rfl

theorem offsetM_steps (q e : ℚ) : (offsetM q e).steps = 9 := by
  rw [offsetM,Work.checkM_steps]
  rfl

theorem equivalentM_steps (q h : ℚ) : (equivalentM q h).steps = 17 := by
  simp only [equivalentM,Meter.both,evalQM_steps]
  rfl

theorem relativeM_steps (q h : ℚ) : (relativeM q h).steps = 29 := by
  simp only [relativeM,Meter.next,equivalentM_steps,calibratedM_steps]

theorem equivalentM_out (q h : ℚ) :
    ((equivalentM q h).out : ℝ) = ((q:ℝ)+1)*((h:ℝ)^2-1)/(2*(h:ℝ)^2+1) := by
  simp [equivalentM,Meter.both,pow_two]

section
variable {q e v : ℝ} (lo : 1 < q) (hi : q < 3)
include lo hi

theorem calibrated_lt_iff (he : 0 ≤ e) :
    e*(e+q) < q*(3-q) ↔ e < critical q false := by
  change _ ↔ e < General.k q/2
  have p : 0 < e+General.k q/2+q := by linarith only [lo,he,General.k_pos lo hi]
  conv_rhs => rw [← mul_lt_mul_iff_left₀ p]
  constructor <;> intro g <;> linarith only [g,General.k_sq lo hi]

theorem relative_lt_iff (hv : 1 ≤ v) :
    (q+1)*(v-1)/(2*v+1) < critical q false ↔ v < General.ratio q := by
  change _ < General.k q/2 ↔ _
  rw [div_lt_iff₀ (show 0 < 2*v+1 by linarith only [hv]),General.ratio,
    lt_div_iff₀ (show 0 < q+1-General.k q by linarith only [lo,General.k_lt lo hi])]
  constructor <;> intro g <;> linarith only [g]

end

variable {q e h : ℚ} (lo : 1 < (q:ℝ)) (hi : (q:ℝ) < 3)
include lo hi

theorem calibratedM_iff (he : 0 ≤ (e:ℝ)) :
    (calibratedM q e).out = true ↔ (e:ℝ) < critical q false := by
  rw [calibratedM,Work.checkM_out,Formula.check_iff]
  simpa using calibrated_lt_iff lo hi he

omit lo hi in
theorem offsetM_iff (q e : ℚ) :
    (offsetM q e).out = true ↔ (e:ℝ) < critical q true := by
  rw [offsetM,Work.checkM_out,Formula.check_iff]
  simp [critical,width]
  constructor <;> intro g <;> linarith only [g]

theorem relativeM_iff (hh : 1 ≤ (h:ℝ)) :
    (relativeM q h).out = true ↔ (h:ℝ)^2 < General.ratio q := by
  have hv : 1 ≤ (h:ℝ)^2 := one_le_pow₀ hh
  have p : 0 ≤ ((equivalentM q h).out : ℝ) := by
    rw [equivalentM_out]
    exact div_nonneg (mul_nonneg (by linarith only [lo]) (sub_nonneg.mpr hv))
      (by linarith only [hv])
  change (calibratedM q (equivalentM q h).out).out = true ↔ _
  rw [calibratedM_iff lo hi p,equivalentM_out,relative_lt_iff lo hi hv]

theorem calibratedM_safe (he : 0 ≤ (e:ℝ)) :
    (calibratedM q e).out = true ↔ ¬ collision q e 0 false := by
  rw [calibratedM_iff lo hi he,collision_iff lo hi false he]
  simp

theorem offsetM_safe (he : 0 ≤ (e:ℝ)) :
    (offsetM q e).out = true ↔ ¬ collision q e 0 true := by
  rw [offsetM_iff,collision_iff lo hi true he]
  simp

theorem relativeM_safe (hh : 1 ≤ (h:ℝ)) :
    (relativeM q h).out = true ↔
      ¬ ∃ x ∈ Set.Ioc 1 (q:ℝ), ∃ y ∈ Set.Ioc 1 (q:ℝ), ∃ v ∈ flexible y,
        ∃ z, FitsScale h (center x) z ∧ FitsScale h v z := by
  rw [relativeM_iff lo hi hh,scale_collision_upto_iff lo hi hh,not_le]

assert_kernel_only imageM_steps
assert_kernel_only imageM_iff
assert_kernel_only calibratedM_steps
assert_kernel_only offsetM_steps
assert_kernel_only equivalentM_steps
assert_kernel_only relativeM_steps
assert_kernel_only equivalentM_out
assert_kernel_only calibrated_lt_iff
assert_kernel_only relative_lt_iff
assert_kernel_only calibratedM_iff
assert_kernel_only offsetM_iff
assert_kernel_only relativeM_iff
assert_kernel_only calibratedM_safe
assert_kernel_only offsetM_safe
assert_kernel_only relativeM_safe

-- Central, boat and twist profiles. A perturbed twist fails.
#guard (imageM (8/3) (11/3) (11/3) (11/3)).out
#guard (imageM (8/3) (11/3) (11/3) (25/9)).out
#guard (imageM (16/7) (27/7) (15/7) (15/7)).out
#guard !(imageM (16/7) (27/7) (15/7) (16/7)).out
#guard (imageM 3 4 4 4).out
#guard !(imageM 4 5 5 5).out
-- Closed noise bands collide at equality in each model.
#guard (calibratedM (16/7) (1/2)).out
#guard !(calibratedM (16/7) (4/7)).out
#guard (offsetM (8/3) (1/5)).out
#guard !(offsetM (8/3) (2/9)).out
#guard (relativeM (75/61) 3).out
#guard !(relativeM (75/61) (7/2)).out

end TetraStereo.Combinatorics.Universal.Noise.Hex
