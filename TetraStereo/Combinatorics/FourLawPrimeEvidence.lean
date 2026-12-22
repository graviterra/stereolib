import TetraStereo.Combinatorics.FourLawSZBounds
import TetraStereo.Combinatorics.FourLawSixGrid

/-! Executable check of the order-six witness, and algebraic steps used in
the written primitive-pair argument. The latter do not assume a scanner tie. -/
namespace TetraStereo.Four.PrimeEvidence
open Finset Law.Spectral.Split.Fourfold Law.Spectral.Anchor.Resolve.Seven.Decagon
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

private def minus {α : Type} (w : α → Bool) : List α → Bool
  | [] => false
  | i::l => if w i then minus w l else !(minus w l)

private theorem eval {α : Type} (w : α → Bool) (l : List α) :
    product l w = if minus w l then (-1 : ℝ) else 1 := by
  induction l with
  | nil => simp [minus,nil_prod]
  | cons i l ih =>
    rw [cons_prod,ih]
    cases h : w i <;> cases g : minus w l <;> norm_num [spin,minus,h,g]

def query : {x : List (ZMod 11) // x.length + 1 = 6} := ⟨[1,2,3,5,6],rfl⟩

private def count (x : ZMod 11 → Bool) : ℕ :=
  ∑ d ∈ univ.erase (0 : ZMod 11), ∑ b, if minus (step b d x) (0::query.val) then 1 else 0

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem agree (x : ZMod 11 → Bool) : movingCounts 6 x query = count x := by
  unfold count movingCounts
  refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => ?_
  rw [eval]
  split <;> norm_num

theorem eleven_counts : movingCounts 6 (left (2 : ZMod 11)) query = 68 ∧
    movingCounts 6 (right (2 : ZMod 11)) query = 52 := by
  rw [agree,agree]
  decide +kernel

variable {K : Type} [Field K]

/-- A cubic product with its reflected copy detects a zero deviation. -/
theorem equilateral (two : (2 : K) ≠ 0) (l a b c : K) (mean : a+b+c=0)
    (tie : (l+a)*(l+b)*(l+c) = (l-a)*(l-b)*(l-c)) : a = 0 ∨ b = 0 ∨ c = 0 := by
  have e : 2 * (a * (b * c)) = 0 := by linear_combination tie - 2*l^2*mean
  simpa only [mul_eq_zero] using (mul_eq_zero.mp e).resolve_left two

/-- Two grids separate the coincident harmonics -2 and 4.
The product of three functions of bandwidth one has no fourth harmonic. -/
theorem two_rotations {z a q : K} (rot : z^6 ≠ 1)
    (first : a - q^2 = 0) (other : a - z^6*q^2 = 0) : q = 0 := by
  have e : (z^6-1) * q^2 = 0 := by linear_combination first - other
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr rot))

/-- The logarithmic coefficients forced in degrees two and three come
from the translated linear factor. -/
theorem correction {a b : K} (two : (2:K) ≠ 0) (ha : a ≠ 0)
    (eq : 8*a^3+9*b^2=0) :
    let e := -3*b/(2*a)
    e^2 = -2*a ∧ e^3 = 3*b := by
  dsimp
  constructor
  · field_simp
    linear_combination eq
  · field_simp
    linear_combination -3*b*eq

open Polynomial
/-- A binary word sampled on a twelve-cycle with exponents -2 through 2
must be constant. Evaluate after multiplying by the square of the input. -/
theorem coset_constant (w : K) (hw : IsPrimitiveRoot w 12) (f : ℕ → K)
    (l a b c d : K)
    (spectrum : ∀ i : ℕ, i < 12 →
      (w^i)^2 * f i = l + a*(w^i) + b*(w^i)^2 + c*(w^i)^3 + d*(w^i)^4)
    (binary : ∀ i : ℕ, i < 12 → f i = 0 ∨ f i = 1) :
    (∀ i : ℕ, i < 12 → f i = 0) ∨ (∀ i : ℕ, i < 12 → f i = 1) := by
  let P : K[X] := C l + C a * X + C b * X^2 + C c * X^3 + C d * X^4
  have deg : P.natDegree ≤ 4 := by
    unfold P
    compute_degree!
  let S := (range 12).image (fun i => w^i)
  have many : S.card = 12 := by
    unfold S
    rw [card_image_of_injOn,card_range]
    exact fun i hi j hj e => hw.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
  have see (i : ℕ) (hi : i < 12) : P.eval (w^i) = (w^i)^2 * f i := by
    rw [spectrum i hi]
    simp [P]
  have hb : ∀ x ∈ S, SixGrid.BinaryAt P x := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    have hi := mem_range.mp h
    unfold SixGrid.BinaryAt
    rw [see i hi]
    rcases binary i hi with e|e
    · left; rw [e,mul_zero]
    right; rw [e,mul_one]
  have ne (i : ℕ) : (w^i)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hw.ne_zero (by decide)))
  rcases SixGrid.nine_samples deg S (by omega) hb with e|e
  · left
    intro i hi
    have a' := see i hi
    rw [e,eval_zero] at a'
    exact (mul_eq_zero.mp a'.symm).resolve_left (ne i)
  right
  intro i hi
  have a' := see i hi
  rw [e,eval_pow,eval_X] at a'
  exact mul_left_cancel₀ (ne i) (a'.symm.trans (mul_one _).symm)

assert_kernel_only eleven_counts
/-- The normalized rows in the odd correction comparison. The second and
third columns have both been multiplied by 1920 to clear denominators. -/
def o2 (j : K) := 80*(2*j-4)*(2*j-6)
def o3 (j : K) := (2*j-6)*(2*j-8)*(2*j-10)*(2*j-12)
def e2 (j : K) := 240*(2*j-2)*(2*j-6)
def e3 (j : K) := 5*(2*j-2)*(2*j-8)*(2*j-10)*(2*j-12)
def c2 (j : K) := -1920*(j-1)
def c3 (j : K) := 960*(j-1)*(j-6)

theorem determinant (j : K) :
    (e2 j-o2 j)*(c3 j-o3 j)-(e3 j-o3 j)*(c2 j-o2 j) =
      5120*j*(j-6)*(j-1)^2*(j+1)*(2*j-1) := by
  unfold o2 o3 e2 e3 c2 c3
  ring

theorem quadratic {p : ℕ} [Fact p.Prime] {j : ℕ} (lo : 14 ≤ j) (hi : 2*j+1 ≤ p-1)
    {x y z : ZMod p} (h₁ : x+y+z = 0)
    (h₂ : o2 (j:ZMod p)*x + e2 (j:ZMod p)*y + c2 (j:ZMod p)*z = 0)
    (h₃ : o3 (j:ZMod p)*x + e3 (j:ZMod p)*y + c3 (j:ZMod p)*z = 0) : z = 0 := by
  let a := (j : ZMod p)
  have nz (m : ℕ) (pos : 0 < m) (lt : m < p) : (m : ZMod p) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff m p).mp h)
  have n2 : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have n5 : (5 : ZMod p) ≠ 0 := by simpa using nz 5 (by decide) (by omega)
  have n0 : (5120 : ZMod p) ≠ 0 := by
    rw [show (5120 : ZMod p) = 2^10 * 5 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ n2) n5
  have nj : a ≠ 0 := nz j (by omega) (by omega)
  have n6 : a-6 ≠ 0 := by
    simpa [Nat.cast_sub (show 6 ≤ j by omega),a] using nz (j-6) (by omega) (by omega)
  have n1 : a-1 ≠ 0 := by
    simpa [Nat.cast_sub (show 1 ≤ j by omega),a] using nz (j-1) (by omega) (by omega)
  have na : a+1 ≠ 0 := by simpa [a] using nz (j+1) (by omega) (by omega)
  have nb : 2*a-1 ≠ 0 := by
    simpa [Nat.cast_sub (show 1 ≤ 2*j by omega),a] using nz (2*j-1) (by omega) (by omega)
  have ne : (e2 a-o2 a)*(c3 a-o3 a)-(e3 a-o3 a)*(c2 a-o2 a) ≠ 0 := by
    rw [determinant]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero n0 nj) n6) (pow_ne_zero 2 n1)) na) nb
  apply mul_left_cancel₀ ne
  unfold a
  linear_combination (e2 (j:ZMod p)-o2 (j:ZMod p))*h₃ -
    (e3 (j:ZMod p)-o3 (j:ZMod p))*h₂ +
    (e3 (j:ZMod p)*o2 (j:ZMod p)-e2 (j:ZMod p)*o3 (j:ZMod p))*h₁

assert_kernel_only determinant
assert_kernel_only quadratic
#print axioms quadratic

assert_kernel_only equilateral
assert_kernel_only two_rotations
assert_kernel_only correction
assert_kernel_only coset_constant
#print axioms eleven_counts
#print axioms coset_constant
end
end TetraStereo.Four.PrimeEvidence
