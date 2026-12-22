import TetraStereo.Gaussian.SequentialTrine

/-! Finite simultaneous-score tests. The geometric rank table and the operational
pair distributions are different inputs. These deterministic bounds use supplied
error budgets. No sampling coverage probability is inferred from counts. -/

noncomputable section
namespace GaussianNoise.Sequential

/-- Eight cells indexed by the high bits. Entries can be signed. -/
structure Table where
  none : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  ab : ℝ
  ac : ℝ
  bc : ℝ
  abc : ℝ
  total : none + a + b + c + ab + ac + bc + abc = 1

namespace Table
variable (p : Table)

def Positive := 0 ≤ p.none ∧ 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧
  0 ≤ p.ab ∧ 0 ≤ p.ac ∧ 0 ≤ p.bc ∧ 0 ≤ p.abc

def highA := p.a + p.ab + p.ac + p.abc
def highB := p.b + p.ab + p.bc + p.abc
def highC := p.c + p.ac + p.bc + p.abc
def bothAB := p.ab + p.abc
def bothAC := p.ac + p.abc
def bothBC := p.bc + p.abc
def matchAB := p.none + p.c + p.ab + p.abc
def matchAC := p.none + p.b + p.ac + p.abc
def matchBC := p.none + p.a + p.bc + p.abc

def FitsRanks := p.highA = 1/2 ∧ p.highB = 1/2 ∧ p.highC = 1/2 ∧
  p.bothAB = 0 ∧ p.bothAC = 0 ∧ p.bothBC = 0 ∧ p.abc = 0

def signed : Table := ⟨-1/2, 1/2, 1/2, 1/2, 0, 0, 0, 0, by norm_num⟩

theorem geometric_unique : p.FitsRanks ↔ p = signed := by
  constructor
  · cases p with
    | mk x a b c ab ac bc abc total =>
      simp only [FitsRanks, highA, highB, highC, bothAB, bothAC, bothBC]
      rintro ⟨ha,hb,hc,hab,hac,hbc,h0⟩
      unfold signed
      congr 1 <;> linarith
  · rintro rfl
    norm_num [FitsRanks, signed, highA, highB, highC, bothAB, bothAC, bothBC]

/-- Independent of a triple-intersection measurement. -/
theorem rank_error (hp : p.Positive) {ε δ : ℝ}
    (ha : 1/2 - ε ≤ p.highA) (hb : 1/2 - ε ≤ p.highB) (hc : 1/2 - ε ≤ p.highC)
    (hab : p.bothAB ≤ δ) (hac : p.bothAC ≤ δ) (hbc : p.bothBC ≤ δ) :
    1/6 ≤ ε + δ := by
  unfold highA at ha
  unfold highB at hb
  unfold highC at hc
  unfold bothAB at hab
  unfold bothAC at hac
  unfold bothBC at hbc
  rcases hp with ⟨h0,_,_,_,_,_,_,h3⟩
  linarith [p.total]

theorem triangle_identity :
    p.matchAB + p.matchAC + p.matchBC = 1 + 2 * (p.none + p.abc) := by
  unfold matchAB matchAC matchBC
  linarith [p.total]

theorem triangle (hp : p.Positive) : 1 ≤ p.matchAB + p.matchAC + p.matchBC := by
  rcases hp with ⟨h0,_,_,_,_,_,_,h3⟩
  linarith [p.triangle_identity]

theorem rate_error (hp : p.Positive) {x y z ε : ℝ}
    (ha : |p.matchAB - x| ≤ ε) (hb : |p.matchAC - y| ≤ ε) (hc : |p.matchBC - z| ≤ ε) :
    1 ≤ x + y + z + 3 * ε := by
  linarith only [p.triangle hp, (abs_le.mp ha).2, (abs_le.mp hb).2, (abs_le.mp hc).2]

theorem finite_counts (hp : p.Positive) {N x y z : ℕ} (hn : 0 < N) {ε : ℝ}
    (ha : |p.matchAB - x / (N : ℝ)| ≤ ε)
    (hb : |p.matchAC - y / (N : ℝ)| ≤ ε)
    (hc : |p.matchBC - z / (N : ℝ)| ≤ ε) :
    (N : ℝ) ≤ (x : ℝ) + y + z + 3 * N * ε := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have h := p.rate_error hp ha hb hc
  rw [← add_div, ← add_div, ← sub_le_iff_le_add, le_div_iff₀ hN] at h
  linarith

open Trine
def matchRate (i j : Fin 3) :=
  tr (line i true * line j true * line i true) +
  tr (line i false * line j false * line i false)

theorem trine_rate {i j : Fin 3} (hij : i ≠ j) : matchRate i j = 1/4 := by
  unfold matchRate
  rw [transitions hij, transitions hij]
  norm_num

theorem trine_exclusion (hp : p.Positive) {ε : ℝ}
    (ha : |p.matchAB - matchRate 0 1| ≤ ε)
    (hb : |p.matchAC - matchRate 0 2| ≤ ε)
    (hc : |p.matchBC - matchRate 1 2| ≤ ε) : 1/12 ≤ ε := by
  have h := p.rate_error hp ha hb hc
  rw [trine_rate (by decide : (0 : Fin 3) ≠ 1),
    trine_rate (by decide : (0 : Fin 3) ≠ 2), trine_rate (by decide : (1 : Fin 3) ≠ 2)] at h
  linarith

/-- An ordinary symmetric distribution attains both error thresholds. -/
theorem sharp_tolerances :
    ∃ q : Table, q.Positive ∧
    q.highA = 1/2 ∧ q.highB = 1/2 ∧ q.highC = 1/2 ∧
    q.bothAB = 1/6 ∧ q.bothAC = 1/6 ∧ q.bothBC = 1/6 ∧
    |q.matchAB - 1/4| = 1/12 ∧ |q.matchAC - 1/4| = 1/12 ∧
    |q.matchBC - 1/4| = 1/12 := by
  refine ⟨⟨0, 1/6, 1/6, 1/6, 1/6, 1/6, 1/6, 0, by norm_num⟩, ?_⟩
  norm_num [Positive, highA, highB, highC, bothAB, bothAC, bothBC, matchAB, matchAC, matchBC]

end Table

/-- d and v bound excess second moments, e bounds reference shortfall,
f bounds error in mean pair product. -/
theorem robust_score {a b c s M D V d v e f : ℝ}
    (hgram : 2 * (3 * rho) * M ≤ D + (3 * rho)^2 * V + 2 * (a+b+c))
    (hd : D ≤ 3 * (1+d)) (hv : V ≤ 1+v) (hm : 3 * (rho-e) ≤ M)
    (hs : |s - (a+b+c)/3| ≤ f) :
    1/4 - d/2 - 3*v/4 - 3*rho*e - f ≤ s := by
  have h := pooled_bound (mul_nonneg (by norm_num) rho_nonneg) hgram hd hv hm
  unfold floorAt at h
  rw [mul_pow, rho_sq] at h
  linarith only [h, rho_sq, (abs_le.mp hs).1]

#print axioms Table.geometric_unique
#print axioms Table.rank_error
#print axioms Table.triangle_identity
#print axioms Table.triangle
#print axioms Table.rate_error
#print axioms Table.finite_counts
#print axioms Table.trine_rate
#print axioms Table.trine_exclusion
#print axioms Table.sharp_tolerances
#print axioms robust_score

end GaussianNoise.Sequential

namespace GaussianNoise.Sequential.Table
open MeasureTheory

/-- Weighted moment of the score sum with high score h and low score l. -/
def moment (p : Table) (k : ℕ) (h l : ℝ) :=
  p.none * (3*l)^k + (p.a+p.b+p.c) * (h+2*l)^k +
  (p.ab+p.ac+p.bc) * (2*h+l)^k + p.abc * (3*h)^k

def fiber (k : ℕ) (z u : ℝ) := signed.moment k (rho*(z+u)) (rho*(z-u))

theorem second (z u : ℝ) : fiber 2 z u = (9/2)*z^2 - (3/2)*u^2 := by
  calc
    _ = rho^2 * (9*z^2 - 3*u^2) := by unfold fiber moment signed; dsimp; ring
    _ = _ := by rw [rho_sq]; ring

theorem fourth (z u : ℝ) :
    fiber 4 z u = 81/4*z^4 - 81/2*(z^2*u^2) + 36*(z*u^3) - 39/4*u^4 := by
  calc
    _ = (rho^2)^2 * (81*z^4 - 162*z^2*u^2 + 144*z*u^3 - 39*u^4) := by
      unfold fiber moment signed
      dsimp
      ring
    _ = _ := by rw [rho_sq]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z U : Ω → ℝ}

theorem signed_second (iz : Integrable (fun x => Z x^2) μ) (iu : Integrable (fun x => U x^2) μ)
    (hz : ∫ x, Z x^2 ∂μ = 1) (hu : ∫ x, U x^2 ∂μ = 1) :
    ∫ x, fiber 2 (Z x) (U x) ∂μ = 3 := by
  simp_rw [second]
  rw [integral_sub (iz.const_mul _) (iu.const_mul _), integral_const_mul, integral_const_mul, hz, hu]
  norm_num

/-- Four explicit moment inputs suffice, including the odd mixed moment. -/
theorem signed_fourth (iz : Integrable (fun x => Z x^4) μ) (iu : Integrable (fun x => U x^4) μ)
    (im : Integrable (fun x => Z x^2 * U x^2) μ) (io : Integrable (fun x => Z x * U x^3) μ)
    (hz : ∫ x, Z x^4 ∂μ = 3) (hu : ∫ x, U x^4 ∂μ = 3)
    (hm : ∫ x, Z x^2 * U x^2 ∂μ = 1) (ho : ∫ x, Z x * U x^3 ∂μ = 0) :
    ∫ x, fiber 4 (Z x) (U x) ∂μ = -9 := by
  simp_rw [fourth]
  have h : Integrable (fun x => 81/4 * Z x^4 - 81/2 * (Z x^2 * U x^2)) μ :=
    (iz.const_mul (81/4)).sub (im.const_mul (81/2))
  have h' : Integrable (fun x => 81/4 * Z x^4 - 81/2 * (Z x^2 * U x^2) +
      36 * (Z x * U x^3)) μ := h.add (io.const_mul 36)
  rw [integral_sub h' (iu.const_mul _), integral_add h (io.const_mul _),
    integral_sub (iz.const_mul _) (im.const_mul _)]
  simp only [integral_const_mul, hz, hu, hm, ho]
  norm_num

theorem impossible_fourth {E : Type*} [MeasurableSpace E] (ν : Measure E) (S : E → ℝ)
    (neg : ∫ x, fiber 4 (Z x) (U x) ∂μ = -9) :
    (∫ x, S x^4 ∂ν) ≠ ∫ x, fiber 4 (Z x) (U x) ∂μ := by
  rw [neg]
  have hp : 0 ≤ ∫ x, S x^4 ∂ν := integral_nonneg (fun _ => by positivity)
  linarith

#print axioms second
#print axioms fourth
#print axioms signed_second
#print axioms signed_fourth
#print axioms impossible_fourth

end GaussianNoise.Sequential.Table
