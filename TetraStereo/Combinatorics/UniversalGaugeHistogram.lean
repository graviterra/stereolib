import TetraStereo.Combinatorics.UniversalGaugePell
import Mathlib.Tactic.NormNum.Prime

/-! # Joint recovery of the number of cells and the partition

The histogram is indexed from zero. Entry j counts paths on j+1 vertices.
Every size used on either side must fit the common bound m. This statement
is conditional on the path expression for multiplicity. In the twelve-cell
case, the number-theoretic condition is discharged inside Lean.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Spectrum

def mass (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => mass h j + (j+1)*h j

def multiplicity (k : ℕ) (h : ℕ → ℕ) (m : ℕ) := code (3*k - 2*mass h m) h m

theorem recover_size {m k l : ℕ} {h g : ℕ → ℕ}
    (fresh : Fresh m) (left : mass h m ≤ k) (right : mass g m ≤ l)
    (eq : multiplicity k h m = multiplicity l g m) : k = l ∧ ∀ i < m, h i = g i := by
  obtain ⟨a,same⟩ := recover fresh eq
  have agree (j : ℕ) (hj : j ≤ m) : mass h j = mass g j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [mass,mass,same j hj,ih (by omega)]
  have := agree m le_rfl
  exact ⟨by omega,same⟩

def witness : Fin 9 → ℕ := ![5,3,29,7,13,17,197,41,5741]

theorem primes (j : Fin 9) : Nat.Prime (witness j) := by
  fin_cases j <;> norm_num [witness]

theorem witness_check : ∀ j : Fin 9, ¬witness j ∣ 2 ∧ witness j ∣ pell (j.val+3) ∧
    ∀ i : Fin 9, i.val < j.val → ¬witness j ∣ pell (i.val+3) := by
  decide +kernel

theorem fresh_nine : Fresh 9 := by
  intro j hj
  let t := (⟨j,hj⟩ : Fin 9)
  obtain ⟨odd,yes,no⟩ := witness_check t
  exact ⟨witness t,primes t,odd,yes,fun i hi => no ⟨i,by omega⟩ hi⟩

theorem twelve {h g : ℕ → ℕ} (left : mass h 9 ≤ 9) (right : mass g 9 ≤ 9)
    (eq : multiplicity 12 h 9 = multiplicity 12 g 9) :
    ∀ i < 9, h i = g i :=
  (recover_size fresh_nine (left.trans (by decide : 9 ≤ 12))
    (right.trans (by decide : 9 ≤ 12)) eq).2

assert_kernel_only recover_size
assert_kernel_only primes
assert_kernel_only witness_check
assert_kernel_only fresh_nine
assert_kernel_only twelve

end TetraStereo.Combinatorics.UniversalStereo.Gauge.Spectrum
