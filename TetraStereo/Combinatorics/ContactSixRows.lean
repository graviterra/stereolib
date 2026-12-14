import TetraStereo.Combinatorics.ContactFourPoint
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Six rows and the obstruction to halving in the indicator lattice

For any number of pinned rows, a signed combination of their indicators
taking only values zero and two produces a new solution when the coefficients
sum to two. For six rows a missing antipodal class supplies such coefficients.
-/

namespace TetraStereo.Combinatorics.ContactSixRows

open TetraStereo.Combinatorics.ContactFourPoint (sign indicator normalized generated)

variable {I J : Type*} {V : Submodule ℝ (I → ℝ)} {p : I}

section General

variable [Fintype J] {x : J → I → Bool} {m : J → ℤ}

def weighted (x : J → I → Bool) (m : J → ℤ) (i : I) : ℤ :=
  ∑ j, m j * indicator (x j) i

/-- The signed half-sum gives an actual pinned solution. -/
theorem half_solution (rows : ∀ j, x j ∈ normalized V p)
    (mass : ∑ j, m j = 2)
    (values : ∀ i, weighted x m i = 0 ∨ weighted x m i = 2) :
    ∃ y ∈ normalized V p, weighted x m = (2 : ℤ) • indicator y := by
  let y := fun i => decide (weighted x m i = 2)
  have eq : weighted x m = (2 : ℤ) • indicator y := by
    funext i
    rcases values i with hi | hi <;> simp [indicator, y, hi]
  refine ⟨y, ⟨?_, ?_⟩, eq⟩
  · have hp : weighted x m p = 0 := by
      simp [weighted, indicator, fun j => (rows j).1]
    simp [y, hp]
  · have hs : sign y = (1 / 2 : ℝ) • ∑ j, (m j : ℝ) • sign (x j) := by
      funext i
      have id (a : I → Bool) : sign a i = 1 - 2 * (indicator a i : ℝ) := by
        unfold sign indicator
        cases a i <;> norm_num
      have hc : ∑ j, (m j : ℝ) = 2 := by exact_mod_cast mass
      have hi := congrFun eq i
      simp only [weighted, Pi.smul_apply, smul_eq_mul] at hi
      have hr : ∑ j, (m j : ℝ) * (indicator (x j) i : ℝ) = 2 * (indicator y i : ℝ) := by
        exact_mod_cast hi
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, id, mul_sub, mul_one,
        Finset.sum_sub_distrib, hc]
      have swap (j : J) : (m j : ℝ) * (2 * (indicator (x j) i : ℝ)) =
          2 * ((m j : ℝ) * (indicator (x j) i : ℝ)) := mul_left_comm _ _ _
      simp_rw [swap, ← Finset.mul_sum, hr]
      ring
    rw [hs]
    exact V.smul_mem _ (V.sum_mem fun j _ => V.smul_mem _ (rows j).2)

/-- Restoring the negative rows adds integer generators to the half. -/
theorem generated_half (rows : ∀ j, x j ∈ normalized V p)
    (units : ∀ j, m j = 1 ∨ m j = -1) (mass : ∑ j, m j = 2)
    (values : ∀ i, weighted x m i = 0 ∨ weighted x m i = 2) :
    ∃ z ∈ generated V p, ∑ j, indicator (x j) = (2 : ℤ) • z := by
  obtain ⟨y, hy, eq⟩ := half_solution rows mass values
  let correction := fun j => if m j = 1 then (0 : I → ℤ) else indicator (x j)
  refine ⟨indicator y + ∑ j, correction j, (generated V p).add_mem
    (Submodule.subset_span ⟨_, hy, rfl⟩) ((generated V p).sum_mem ?_), ?_⟩
  · intro j _
    unfold correction
    split
    · exact (generated V p).zero_mem
    · exact Submodule.subset_span ⟨_, rows j, rfl⟩
  · rw [smul_add, ← eq]
    funext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, weighted,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases units j with h | h <;> simp [correction, h]
    ring

end General

abbrev Pattern := Bool × Bool × Bool × Bool

/-- The first bit fixes the orientation and evenness fixes the last bit. -/
def label (v : Fin 6 → Bool) : Pattern :=
  (v 0 ^^ v 1, v 0 ^^ v 2, v 0 ^^ v 3, v 0 ^^ v 4)

def evenBits (v : Fin 6 → Bool) : Bool :=
  !(v 0 ^^ v 1 ^^ v 2 ^^ v 3 ^^ v 4 ^^ v 5)

private def mask (q : Pattern) : Fin 6 → Bool :=
  let (a,b,c,d) := q
  ![false,a,b,c,d,a ^^ b ^^ c ^^ d]

-- Complement the mask when at least three of its four free bits are set.
private def coeff (q : Pattern) (j : Fin 6) : ℤ :=
  let complement := (mask q 1 && mask q 2 && (mask q 3 || mask q 4)) ||
    (mask q 3 && mask q 4 && (mask q 1 || mask q 2))
  if mask q j ^^ complement then -1 else 1

private theorem mass_two : ∀ q : Pattern, q ≠ (false,false,false,false) →
    ∑ j, coeff q j = 2 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  decide +kernel

private theorem allowed (q : Pattern) (v : Fin 6 → Bool)
    (h : evenBits v = true) (miss : label v ≠ q) (nz : q ≠ (false,false,false,false)) :
    (∑ j, coeff q j * (v j).toNat) = 0 ∨ (∑ j, coeff q j * (v j).toNat) = 2 := by
  have check : ∀ q : Pattern, ∀ a b c d e f : Bool,
      let w := ![a,b,c,d,e,f]
      evenBits w = true → label w ≠ q → q ≠ (false,false,false,false) →
        (∑ j, coeff q j * (w j).toNat) = 0 ∨ (∑ j, coeff q j * (w j).toNat) = 2 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    decide +kernel
  have eq : ![v 0,v 1,v 2,v 3,v 4,v 5] = v := by funext j; fin_cases j <;> rfl
  have hc := check q (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  rw [eq] at hc
  exact hc h miss nz

variable {x : Fin 6 → I → Bool}

def classes (x : Fin 6 → I → Bool) (i : I) := label (fun j => x j i)

/-- A missing class is automatically nonconstant because of the pin. -/
theorem missing (rows : ∀ j, x j ∈ normalized V p)
    (even : ∀ i, evenBits (fun j => x j i) = true)
    (q : Pattern) (miss : ∀ i, classes x i ≠ q) :
    ∃ z ∈ generated V p, ∑ j, indicator (x j) = (2 : ℤ) • z := by
  have nz : q ≠ (false,false,false,false) := by
    intro eq
    apply miss p
    simp [classes, label, fun j => (rows j).1, eq]
  apply generated_half rows _ (mass_two q nz)
  · exact fun i => allowed q _ (even i) (miss i) nz
  · intro j
    dsimp only [coeff]
    split <;> simp

theorem all_classes (rows : ∀ j, x j ∈ normalized V p)
    (even : ∀ i, evenBits (fun j => x j i) = true)
    (fail : ¬ ∃ z ∈ generated V p, ∑ j, indicator (x j) = (2 : ℤ) • z) :
    Function.Surjective (classes x) := by
  intro q
  by_contra h
  exact fail (missing rows even q fun i hi => h ⟨i, hi⟩)

private theorem recover (v : Fin 6 → Bool) (hv : evenBits v = true) (j : Fin 6) :
    v j = (v 0 ^^ mask (label v) j) := by
  have check : ∀ a b c d e f : Bool,
      let w := ![a,b,c,d,e,f]
      evenBits w = true → ∀ k, w k = (w 0 ^^ mask (label w) k) := by decide +kernel
  have eq : ![v 0,v 1,v 2,v 3,v 4,v 5] = v := by funext k; fin_cases k <;> rfl
  have hc := check (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  rw [eq] at hc
  exact hc hv j

/-- Each even column is present, possibly with all six bits complemented. -/
theorem covers (rows : ∀ j, x j ∈ normalized V p)
    (even : ∀ i, evenBits (fun j => x j i) = true)
    (fail : ¬ ∃ z ∈ generated V p, ∑ j, indicator (x j) = (2 : ℤ) • z)
    (v : Fin 6 → Bool) (hv : evenBits v = true) :
    ∃ i : I, ∃ b : Bool, ∀ j, x j i = (b ^^ v j) := by
  obtain ⟨i, hi⟩ := all_classes rows even fail (label v)
  refine ⟨i, x 0 i ^^ v 0, fun j => ?_⟩
  have e : x j i = (x 0 i ^^ mask (classes x i) j) := recover _ (even i) j
  rw [e, hi, recover v hv j]
  cases x 0 i <;> cases v 0 <;> cases mask (label v) j <;> decide

theorem sixteen [Fintype I] (rows : ∀ j, x j ∈ normalized V p)
    (even : ∀ i, evenBits (fun j => x j i) = true)
    (fail : ¬ ∃ z ∈ generated V p, ∑ j, indicator (x j) = (2 : ℤ) • z) :
    16 ≤ Fintype.card I := by
  simpa [Pattern, Fintype.card_prod] using
    Fintype.card_le_of_surjective _ (all_classes rows even fail)

section OddPoint

variable [Fintype I] [Fintype J]

/-- When every solution has even weight, so does every vector of the
generated indicator lattice. -/
theorem even_generated (positive : ∀ a ∈ normalized V p, Even (∑ i, indicator a i))
    {z : I → ℤ} (hz : z ∈ generated V p) : Even (∑ i, z i) := by
  unfold generated at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    exact positive a ha
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact hu.add hv
  | smul r u _ hu =>
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact hu.mul_left r

/-- A circuit whose total weight is not divisible by four gives an odd
integer point in the real subspace. The number of rows is unrestricted. -/
theorem odd_point {r : J → I → Bool} (rows : ∀ j, r j ∈ normalized V p)
    (base : (fun _ => (1 : ℝ)) ∈ V)
    (circuit : ∀ i, (∑ j, indicator (r j) i) % 2 = 0)
    (bad : (∑ i, ∑ j, indicator (r j) i) % 4 ≠ 0) :
    ∃ z : I → ℤ, (fun i => (z i : ℝ)) ∈ V ∧ Odd (∑ i, z i) ∧
      ∑ j, indicator (r j) = (2 : ℤ) • z := by
  let z := fun i => (∑ j, indicator (r j) i) / 2
  have eq (i : I) : ∑ j, indicator (r j) i = 2 * z i := by
    have hi := circuit i
    unfold z
    omega
  refine ⟨z, ?_, ?_, ?_⟩
  · have h (j : J) : (fun i => (indicator (r j) i : ℝ)) ∈ V := by
      have e : (fun i => (indicator (r j) i : ℝ)) =
          (1 / 2 : ℝ) • ((fun _ => (1 : ℝ)) - sign (r j)) := by
        funext i
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sign, indicator]
        cases r j i <;> norm_num
      rw [e]
      exact V.smul_mem _ (V.sub_mem base (rows j).2)
    have e : (fun i => (z i : ℝ)) =
        (1 / 2 : ℝ) • ∑ j, fun i => (indicator (r j) i : ℝ) := by
      funext i
      have conv : ∑ j, (indicator (r j) i : ℝ) = 2 * (z i : ℝ) := by exact_mod_cast eq i
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, conv]
      ring
    rw [e]
    exact V.smul_mem _ (V.sum_mem fun j _ => h j)
  · simp_rw [eq, ← Finset.mul_sum] at bad
    exact ⟨(∑ i, z i) / 2, by omega⟩
  · funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using eq i

/-- Failure of divisibility by four on a six-row relation forces at
least sixteen arms whenever all pinned solutions have even weight. -/
theorem weight_obstruction (positive : ∀ a ∈ normalized V p, Even (∑ i, indicator a i))
    (rows : ∀ j, x j ∈ normalized V p)
    (even : ∀ i, evenBits (fun j => x j i) = true)
    (bad : (∑ i, ∑ j, indicator (x j) i) % 4 ≠ 0) :
    16 ≤ Fintype.card I := by
  apply sixteen rows even
  rintro ⟨z, hz, eq⟩
  obtain ⟨k, hk⟩ := even_generated positive hz
  have e (i : I) : ∑ j, indicator (x j) i = 2 * z i := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun eq i
  simp_rw [e, ← Finset.mul_sum] at bad
  omega

end OddPoint

end TetraStereo.Combinatorics.ContactSixRows

assert_kernel_only TetraStereo.Combinatorics.ContactSixRows.half_solution
assert_kernel_only TetraStereo.Combinatorics.ContactSixRows.generated_half
assert_kernel_only TetraStereo.Combinatorics.ContactSixRows.missing
assert_kernel_only TetraStereo.Combinatorics.ContactSixRows.all_classes
assert_kernel_only TetraStereo.Combinatorics.ContactSixRows.sixteen
assert_kernel_only TetraStereo.Combinatorics.ContactSixRows.even_generated
assert_kernel_only TetraStereo.Combinatorics.ContactSixRows.odd_point
assert_kernel_only TetraStereo.Combinatorics.ContactSixRows.covers
assert_kernel_only TetraStereo.Combinatorics.ContactSixRows.weight_obstruction
