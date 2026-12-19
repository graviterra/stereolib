import TetraStereo.Combinatorics.UniversalSpinMirrorInterior

/-!
# A rational two-input test for the four-site model

This evaluates the exact image test and retains every minimizing
sector. An impossible reading rejects every row. The accepted range
is the input interval |t| ≤ 1 of the specified mathematical family.
-/
namespace TetraStereo.Combinatorics.SpinReturn.MirrorVolume
open MirrorSectors MirrorSectors.Sector

def magQ (e : ℚ) := (4*e - 21) / 9

def scoreQ (e v : ℚ) :=
  let m := magQ e
  let a := 3*m + 1
  576 * (v - (18*(a^2 - m) - a^3 + 3*a*m/4) / 144)

private def accepts (c : ℚ) : Sector → Bool
  | a0 => decide (c ≤ -1/8)
  | b0 => decide (1/8 ≤ c)
  | c1 => decide (-1/8 ≤ c ∧ c ≤ 1/8)
  | _ => false

/-- The inputs are the largest energy and the squared tetrahedral volume. -/
def phaseQ (e v : ℚ) (s : Sector) : Bool :=
  let m := magQ e
  let c := scoreQ e v
  decide (0 ≤ m ∧ m ≤ 1 ∧ c^2 = m^3) && accepts c s

theorem magQ_eq (e : ℚ) : (magQ e : ℝ) = mag e := by
  unfold magQ mag
  push_cast
  rfl

theorem scoreQ_eq (e v : ℚ) : (scoreQ e v : ℝ) = score e v := by
  unfold scoreQ score baseline magQ
  push_cast
  rfl

private theorem validQ_iff (e v : ℚ) :
    (0 ≤ magQ e ∧ magQ e ≤ 1 ∧ (scoreQ e v)^2 = (magQ e)^3) ↔ Valid e v := by
  rw [Valid, ← magQ_eq, ← scoreQ_eq]
  norm_cast

private theorem accepts_iff (e v : ℚ) (s : Sector) :
    accepts (scoreQ e v) s = true ↔ predicts e v s := by
  rw [predicts, ← scoreQ_eq]
  rw [show (1/8 : ℝ) = ((1/8 : ℚ) : ℝ) by norm_num,
      show (-1/8 : ℝ) = ((-1/8 : ℚ) : ℝ) by norm_num]
  simp only [Rat.cast_le]
  cases s <;> simp [accepts]

theorem phaseQ_iff (e v : ℚ) (s : Sector) :
    phaseQ e v s = true ↔ ∃ t, Realizes t e v ∧ Ground t s := by
  rw [← phase_iff, phaseQ, Bool.and_eq_true, decide_eq_true_eq, validQ_iff, accepts_iff]

/-- Any base triple with the same prescribed mean and radius.
A scalene base need not admit the site reflection tested by phaseQ. -/
def spatialQ (e v : ℚ) : Bool :=
  decide (0 ≤ magQ e ∧ magQ e ≤ 1 ∧ (scoreQ e v)^2 ≤ (magQ e)^3)

theorem spatialQ_iff (e v : ℚ) : spatialQ e v = true ↔ CircleRealizes e v := by
  rw [spatialQ, decide_eq_true_eq, filled_iff, ← magQ_eq, ← scoreQ_eq]
  norm_cast

/-- Return the three possible low rows in odd, triplet, even order. -/
def mask (e v : ℚ) : List Bool := [a0,c1,b0].map (phaseQ e v)

/-- Two opposite singlets, both crossings, the cusp and an impossible combination. -/
theorem replay :
    mask (15/2) (835/576) = [true,false,false] ∧
    mask (93/16) (81/256) = [true,true,false] ∧
    mask (21/4) (17/144) = [false,true,false] ∧
    mask (93/16) (365/1152) = [false,true,true] ∧
    mask (15/2) (93/64) = [false,false,true] ∧
    mask (15/2) (17/144) = [false,false,false] := by
  norm_num [mask, phaseQ, scoreQ, magQ, accepts]

/-- The midpoint of two opposite squared volumes is realizable,
but it has a scalene base and no reflection swapping two base sites. -/
theorem interior_replay :
    spatialQ (15/2) (209/144) = true ∧
    mask (15/2) (209/144) = [false,false,false] ∧
    spatialQ (15/2) (17/144) = false := by
  norm_num [spatialQ, mask, phaseQ, scoreQ, magQ, accepts]

assert_kernel_only spatialQ_iff
assert_kernel_only interior_replay
assert_kernel_only replay
assert_kernel_only magQ_eq
assert_kernel_only scoreQ_eq
assert_kernel_only phaseQ_iff

end TetraStereo.Combinatorics.SpinReturn.MirrorVolume
