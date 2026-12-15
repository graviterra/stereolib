import Mathlib.Algebra.BigOperators.Ring.Finset
import TetraStereo.KernelOnly

/-! # Even incidence from two character sums

Filter the cells through a prescribed set of positions. Each support of
largest size indexes a pair, and each smaller cell indexes one term with
a positive size deficit. The hypotheses supply the two scaled character
equations on this same list. Changing the initial right sign multiplies
the second conversion factor by a power of minus one. No independence
of the character signs or of the conversion factors is required.
-/

namespace TetraStereo.Combinatorics.ContactExteriorIncidence

open Finset

/-- A character value, encoded by its negative bit. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- At positive deficit the two scaled contributions cancel modulo four. -/
theorem lower_residue (a b : Bool) (d : ℕ) (hd : 0 < d) :
    4 ∣ (2 : ℤ) ^ d * sgn a + 2 ^ d * sgn b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [pow_succ]
  cases a <;> cases b <;> simp [sgn] <;> omega

/-- The common conversion sign includes the left prefix and the triangle.
An odd count on the right makes exactly one system sum to zero on the pair. -/
theorem pair_residue (a b c : Bool) (r : ℕ) (odd : r % 2 = 1) :
    4 ∣ (sgn a + sgn b) + sgn c * (sgn a + (-1 : ℤ) ^ r * sgn b) - 2 := by
  have flip : (-1 : ℤ) ^ r = -1 := by
    calc
      _ = (-1 : ℤ) ^ (2 * (r / 2) + 1) := congrArg ((-1 : ℤ) ^ ·) (by omega)
      _ = -1 := by rw [pow_succ, pow_mul]; simp
  rw [flip]
  cases a <;> cases b <;> cases c <;> decide

variable {T L : Type*}

/-- The largest supports through the tested positions have even incidence.
The two equations use one index per largest pair and one per smaller cell. -/
theorem even_top (top : Finset T) (lower : Finset L)
    (a b c : T → Bool) (u v : L → Bool) (d : L → ℕ) (r : ℕ)
    (odd : r % 2 = 1) (gap : ∀ j ∈ lower, 0 < d j)
    (actual : (∑ i ∈ top, (sgn (a i) + sgn (b i))) +
      (∑ j ∈ lower, (2 : ℤ) ^ d j * sgn (u j)) = 0)
    (reading : (∑ i ∈ top, sgn (c i) * (sgn (a i) + (-1 : ℤ) ^ r * sgn (b i))) +
      (∑ j ∈ lower, (2 : ℤ) ^ d j * sgn (v j)) = 0) :
    2 ∣ top.card := by
  have hi : 4 ∣ ∑ i ∈ top, ((sgn (a i) + sgn (b i)) +
      sgn (c i) * (sgn (a i) + (-1 : ℤ) ^ r * sgn (b i)) - 2) :=
    dvd_sum fun i _ => pair_residue _ _ _ r odd
  have lo : 4 ∣ ∑ j ∈ lower, ((2 : ℤ) ^ d j * sgn (u j) + 2 ^ d j * sgn (v j)) :=
    dvd_sum fun j hj => lower_residue _ _ _ (gap j hj)
  rw [sum_sub_distrib, sum_add_distrib, sum_const, Int.nsmul_eq_mul] at hi
  rw [sum_add_distrib] at lo
  obtain ⟨k, hk⟩ := dvd_add hi lo
  have eq : (top.card : ℤ) = -2 * k := by omega
  omega

variable {X : Type*} [DecidableEq X]

/-- The boundary condition on a finite uniform family of right supports. -/
def closed (family : Finset (Finset X)) : Prop :=
  ∀ w ∈ family, ∀ i ∈ w, 2 ∣ (family.filter (fun v => w.erase i ⊆ v)).card

/-- Each position in a member can be omitted without losing any other
position of that member. -/
theorem replace_one (family : Finset (Finset X)) (cycle : closed family)
    (w : Finset X) (hw : w ∈ family) (uniform : ∀ v ∈ family, v.card = w.card)
    (i : X) (hi : i ∈ w) :
    ∃ v ∈ family, w.erase i ⊆ v ∧ i ∉ v := by
  let face := family.filter (fun v => w.erase i ⊆ v)
  have mem : w ∈ face := mem_filter.mpr ⟨hw, erase_subset _ _⟩
  have even : 2 ∣ face.card := cycle w hw i hi
  have pos : 0 < face.card := card_pos.mpr ⟨w, mem⟩
  have pos' : 0 < (face.erase w).card := by rw [card_erase_of_mem mem]; omega
  obtain ⟨v, hv⟩ := card_pos.mp pos'
  obtain ⟨ne, hv⟩ := mem_erase.mp hv
  obtain ⟨hv, sub⟩ := mem_filter.mp hv
  refine ⟨v, hv, sub, fun hit => ne ?_⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (uniform v hv).le
  intro x hx
  by_cases e : x = i
  · exact e.symm ▸ hit
  · exact sub (mem_erase.mpr ⟨e, hx⟩)

/-- The neighbours obtained by deleting different positions are distinct. -/
theorem boundary_bound (family : Finset (Finset X)) (cycle : closed family)
    (w : Finset X) (hw : w ∈ family) (uniform : ∀ v ∈ family, v.card = w.card) :
    w.card + 1 ≤ family.card := by
  classical
  let f := fun i => if hi : i ∈ w then
    Classical.choose (replace_one family cycle w hw uniform i hi) else w
  have spec (i : X) (hi : i ∈ w) :
      f i ∈ family ∧ w.erase i ⊆ f i ∧ i ∉ f i := by
    simp only [f, dif_pos hi]
    exact Classical.choose_spec (replace_one family cycle w hw uniform i hi)
  have bound : w.card ≤ (family.erase w).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have h := spec i hi
      exact mem_erase.mpr ⟨fun eq => h.2.2 (eq.symm ▸ hi), h.1⟩
    · intro i hi j hj eq
      by_contra ne
      have mem : i ∈ f j := (spec j hj).2.1 (mem_erase.mpr ⟨ne, hi⟩)
      exact (spec i hi).2.2 (eq.symm ▸ mem)
  rw [card_erase_of_mem hw] at bound
  have pos : 0 < family.card := card_pos.mpr ⟨w, hw⟩
  omega

end TetraStereo.Combinatorics.ContactExteriorIncidence

assert_kernel_only TetraStereo.Combinatorics.ContactExteriorIncidence.lower_residue
assert_kernel_only TetraStereo.Combinatorics.ContactExteriorIncidence.pair_residue
assert_kernel_only TetraStereo.Combinatorics.ContactExteriorIncidence.even_top
assert_kernel_only TetraStereo.Combinatorics.ContactExteriorIncidence.replace_one
assert_kernel_only TetraStereo.Combinatorics.ContactExteriorIncidence.boundary_bound
