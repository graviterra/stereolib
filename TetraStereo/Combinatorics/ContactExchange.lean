import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Exchange at a basic point of a cube section

Let A be a real linear map on a finite coordinate space. At a basic point
of the intersection of its kernel with the unit cube, the columns indexed
by strictly interior coordinates are independent. Suppose every basic
point has the same number of free coordinates and all of them vanish.
Then any nonzero column in the span of a basic point's free columns
is one of them up to sign. No entry or column-sum hypothesis is required.
-/

namespace TetraStereo.Combinatorics.ContactExchange

open Finset

variable {I W : Type*} [Fintype I] [DecidableEq I] [AddCommGroup W] [Module ℝ W]

noncomputable def free (x : I → ℝ) : Finset I := univ.filter (fun i => |x i| < 1)

noncomputable def axis (j : I) : I → ℝ := fun i => if i = j then 1 else 0

noncomputable def column (A : (I → ℝ) →ₗ[ℝ] W) (j : I) : W := A (axis j)

def Supported (z : I → ℝ) (S : Finset I) : Prop := ∀ i, i ∉ S → z i = 0

/-- Independence of the free columns is expressed by the absence of
nonzero kernel vectors supported there. -/
structure Basic (A : (I → ℝ) →ₗ[ℝ] W) (x : I → ℝ) : Prop where
  box : ∀ i, |x i| ≤ 1
  kernel : A x = 0
  independent : ∀ z, A z = 0 → Supported z (free x) → z = 0

def Centered (x : I → ℝ) : Prop := ∀ i ∈ free x, x i = 0

variable {A : (I → ℝ) →ₗ[ℝ] W} {x d : I → ℝ} {j : I}

omit [DecidableEq I] in
theorem mem_free {i : I} : i ∈ free x ↔ |x i| < 1 := by simp [free]

omit [DecidableEq I] in
private theorem fixed_abs (hx : Basic A x) (fixed : j ∉ free x) : |x j| = 1 :=
  le_antisymm (hx.box j) (le_of_not_gt (fun h => fixed (mem_free.mpr h)))

omit [Fintype I] in
/-- Take the largest step bounded by two and by each free coordinate.
Either the incoming coordinate reaches its opposite endpoint or a free
coordinate reaches one of the two faces. -/
private theorem step_size (S : Finset I) (outside : j ∉ S) (d : I → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 2 ∧ (∀ i ∈ S, t * |d i| ≤ 1) ∧
      (t = 2 ∨ ∃ i ∈ S, t * |d i| = 1) := by
  let w := fun i => if i = j then (1 / 2 : ℝ) else |d i|
  obtain ⟨k, hk, largest⟩ := exists_max_image (insert j S) w (by simp)
  have half := largest j (mem_insert_self _ _)
  rw [show w j = 1 / 2 by simp [w]] at half
  have pos : 0 < w k := by linarith
  have weight (i : I) (hi : i ∈ S) : w i = |d i| :=
    if_neg (show i ≠ j from fun e => outside (e ▸ hi))
  refine ⟨1 / w k, one_div_pos.mpr pos, (div_le_iff₀ pos).mpr (by linarith), ?_, ?_⟩
  · intro i hi
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ pos, one_mul, ← weight i hi]
    exact largest i (mem_insert_of_mem hi)
  · rcases mem_insert.mp hk with rfl | inside
    · left
      norm_num [w]
    · right
      exact ⟨k, inside, by rw [← weight k inside, div_mul_cancel₀ _ pos.ne']⟩

/-- One extra column admits only one direction, up to a scalar, in the
kernel restricted to the enlarged free set. A saturated nonzero coordinate
of that direction restores independence. -/
private theorem new_independent (hx : Basic A x) (hd : A d = 0) (dj : d j = -1)
    (ds : Supported d (insert j (free x))) {S : Finset I}
    (sub : S ⊆ insert j (free x)) (hit : ∃ k, k ∉ S ∧ d k ≠ 0) :
    ∀ z, A z = 0 → Supported z S → z = 0 := by
  intro z hz supp
  have rel : z + z j • d = 0 := by
    apply hx.independent
    · simp [hz, hd]
    · intro i hi
      by_cases e : i = j
      · subst i
        simp [dj]
      · have out : i ∉ insert j (free x) := by simp [e, hi]
        simp [ds i out, supp i (fun h => out (sub h))]
  obtain ⟨k, hk, dk⟩ := hit
  have prod : z j * d k = 0 := by simpa [supp k hk] using congrFun rel k
  have zero := (mul_eq_zero.mp prod).resolve_right dk
  simpa [zero] using rel

/-- Move from a centered basic point in the direction x_j times d.
The returned point is again basic. -/
theorem exchange_step (hx : Basic A x) (center : Centered x) (fixed : j ∉ free x)
    (hd : A d = 0) (dj : d j = -1) (ds : Supported d (insert j (free x))) :
    ∃ t : ℝ, 0 < t ∧ Basic A (x + (t * x j) • d) ∧
      free (x + (t * x j) • d) ⊆ insert j (free x) := by
  obtain ⟨t, pos, two, bounds, stop⟩ := step_size _ fixed d
  let y := x + (t * x j) • d
  have sign := fixed_abs hx fixed
  have incoming : |y j| = |1 - t| := by
    have e : y j = (1 - t) * x j := by
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dj]
      ring
    rw [e, abs_mul, sign, mul_one]
  have old (i : I) (hi : i ∈ free x) : |y i| = t * |d i| := by
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, center i hi, zero_add,
      abs_mul, sign, abs_of_pos pos, mul_one]
  have other (i : I) (out : i ∉ insert j (free x)) : |y i| = 1 := by
    have eq : y i = x i := by simp [y, ds i out]
    rw [eq]
    exact fixed_abs hx (fun h => out (mem_insert_of_mem h))
  have sub : free y ⊆ insert j (free x) := by
    intro i hi
    by_contra out
    exact (mem_free.mp hi).ne (other i out)
  have hit : ∃ k, k ∉ free y ∧ d k ≠ 0 := by
    rcases stop with e | ⟨k, hk, eq⟩
    · refine ⟨j, ?_, by rw [dj]; norm_num⟩
      rw [mem_free, incoming, e]
      norm_num
    · refine ⟨k, ?_, ?_⟩
      · rw [mem_free, old k hk, eq]
        simp
      · intro h
        simp [h] at eq
  refine ⟨t, pos, ⟨?_, ?_, new_independent hx hd dj ds sub hit⟩, sub⟩
  · intro i
    change |y i| ≤ 1
    by_cases inside : i ∈ insert j (free x)
    · rcases mem_insert.mp inside with rfl | hi
      · rw [incoming, abs_le]
        constructor <;> linarith
      · rw [old i hi]
        exact bounds i hi
    · exact (other i inside).le
  · simp [hx.kernel, hd]

/-- If the endpoint is centered with at least as many free coordinates,
then one coordinate leaves, j enters, and the step has length one. -/
theorem single_exchange (hx : Basic A x) (center : Centered x) (fixed : j ∉ free x)
    (hd : A d = 0) (dj : d j = -1) (ds : Supported d (insert j (free x)))
    (nontrivial : ∃ i ∈ free x, d i ≠ 0)
    (rigid : ∀ y, Basic A y → Centered y ∧ (free x).card ≤ (free y).card) :
    ∃ i ∈ free x, |d i| = 1 ∧ (∀ k, k ≠ j → k ≠ i → d k = 0) ∧
      Basic A (x + x j • d) ∧ free (x + x j • d) = (insert j (free x)).erase i := by
  obtain ⟨t, pos, hy, sub⟩ := exchange_step hx center fixed hd dj ds
  let y := x + (t * x j) • d
  obtain ⟨cy, count⟩ := rigid y hy
  obtain ⟨i, hi, ne⟩ := nontrivial
  have sign := fixed_abs hx fixed
  have nz : x j ≠ 0 := by intro h; simp [h] at sign
  have old (k : I) (hk : k ∈ free x) : y k = (t * x j) * d k := by simp [y, center k hk]
  have lost : i ∉ free y := by
    intro mem
    have eq := cy i mem
    rw [old i hi] at eq
    exact mul_ne_zero (mul_ne_zero pos.ne' nz) ne eq
  have eq : free y = (insert j (free x)).erase i := by
    apply eq_of_subset_of_card_le
    · intro k hk
      exact mem_erase.mpr ⟨fun e => lost (e ▸ hk), sub hk⟩
    · rw [card_erase_of_mem (mem_insert_of_mem hi), card_insert_of_notMem fixed]
      simpa using count
  have ji : j ≠ i := fun e => fixed (e.symm ▸ hi)
  have enters : j ∈ free y := by rw [eq]; simp [ji]
  have length : t = 1 := by
    have h : x j + t * x j * -1 = 0 := by
      simpa only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dj] using cy j enters
    have prod : (1 - t) * x j = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right nz)).symm
  have norm := fixed_abs hy lost
  change |y i| = 1 at norm
  rw [old i hi, length, one_mul, abs_mul, sign, one_mul] at norm
  refine ⟨i, hi, norm, ?_, ?_, ?_⟩
  · intro k kj ki
    by_cases hk : k ∈ free x
    · have kept : k ∈ free y := by rw [eq]; simp [ki, hk]
      have h := cy k kept
      rw [old k hk] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero pos.ne' nz)
    · exact ds k (by simp [kj, hk])
  · simpa only [length, one_mul] using hy
  · simpa only [y, length, one_mul] using eq

omit [Fintype I] in
private theorem span_support (S : Finset I) {w : W}
    (h : w ∈ Submodule.span ℝ (column A '' (S : Set I))) :
    ∃ c : I → ℝ, Supported c S ∧ A c = w := by
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    refine ⟨axis i, ?_, rfl⟩
    intro k hk
    have ne : k ≠ i := fun e => hk (e.symm ▸ (show i ∈ S from hi))
    simp [axis, ne]
  | zero => exact ⟨0, fun _ _ => rfl, map_zero A⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc, rfl⟩ := ha
    obtain ⟨d, hd, rfl⟩ := hb
    exact ⟨c + d, fun k hk => by simp [hc k hk, hd k hk], map_add A c d⟩
  | smul r w _ hw =>
    obtain ⟨c, hc, rfl⟩ := hw
    exact ⟨r • c, fun k hk => by simp [hc k hk], map_smul A r c⟩

/-- Local classification. It suffices that the chosen basic point has
minimum free count and that every basic point is centered. -/
theorem signed_copy (hx : Basic A x)
    (rigid : ∀ y, Basic A y → Centered y ∧ (free x).card ≤ (free y).card)
    (nz : column A j ≠ 0)
    (span : column A j ∈ Submodule.span ℝ (column A '' (free x : Set I))) :
    ∃ i ∈ free x, column A j = column A i ∨ column A j = -column A i := by
  by_cases fixed : j ∈ free x
  · exact ⟨j, fixed, Or.inl rfl⟩
  obtain ⟨c, support, image⟩ := span_support (free x) span
  let d := c - axis j
  have hd : A d = 0 := by
    rw [show d = c - axis j from rfl, map_sub, image]
    exact sub_self _
  have dj : d j = -1 := by simp [d, axis, support j fixed]
  have ds : Supported d (insert j (free x)) := by
    intro k out
    have kj : k ≠ j := fun e => out (mem_insert.mpr (Or.inl e))
    have hk : k ∉ free x := fun h => out (mem_insert_of_mem h)
    simp [d, axis, kj, support k hk]
  have nontrivial : ∃ i ∈ free x, d i ≠ 0 := by
    by_contra no
    have zero : c = 0 := by
      funext k
      by_cases hk : k ∈ free x
      · have kj : k ≠ j := fun e => fixed (e ▸ hk)
        have h : d k = 0 := by_contra fun ne => no ⟨k, hk, ne⟩
        simpa [d, axis, kj] using h
      · exact support k hk
    exact nz (image.symm.trans (by rw [zero, map_zero]))
  obtain ⟨i, hi, norm, others, _, _⟩ :=
    single_exchange hx (rigid x hx).1 fixed hd dj ds nontrivial rigid
  have ij : i ≠ j := fun e => fixed (e ▸ hi)
  have coeff : c = d i • axis i := by
    funext k
    by_cases ki : k = i
    · subst k
      simp [d, axis, ij]
    by_cases kj : k = j
    · subst k
      simp [axis, support j fixed, ij.symm]
    · have h := others k kj ki
      simpa [d, axis, ki, kj] using h
  have signed : column A j = d i • column A i := by
    rw [← image, coeff, map_smul]
    rfl
  refine ⟨i, hi, ?_⟩
  rcases le_total 0 (d i) with pos | neg
  · rw [abs_of_nonneg pos] at norm
    exact Or.inl (by rw [signed, norm, one_smul])
  · rw [abs_of_nonpos neg] at norm
    exact Or.inr (by rw [signed, show d i = -1 by linarith, neg_one_smul])

/-- If every basic point has r free entries and they all vanish, spanning
by the free columns at x forces each column to be zero or a signed copy
of a free column at x. -/
theorem classification (r : ℕ)
    (shape : ∀ y, Basic A y → Centered y ∧ (free y).card = r)
    (hx : Basic A x)
    (spanning : ∀ j, column A j ∈ Submodule.span ℝ (column A '' (free x : Set I))) :
    ∀ j, column A j = 0 ∨ ∃ i ∈ free x,
      column A j = column A i ∨ column A j = -column A i := by
  intro j
  by_cases zero : column A j = 0
  · exact Or.inl zero
  refine Or.inr (signed_copy hx ?_ zero (spanning j))
  intro y hy
  exact ⟨(shape y hy).1, ((shape x hx).2.trans (shape y hy).2.symm).le⟩

assert_kernel_only TetraStereo.Combinatorics.ContactExchange.mem_free
assert_kernel_only TetraStereo.Combinatorics.ContactExchange.exchange_step
assert_kernel_only TetraStereo.Combinatorics.ContactExchange.single_exchange
assert_kernel_only TetraStereo.Combinatorics.ContactExchange.signed_copy
assert_kernel_only TetraStereo.Combinatorics.ContactExchange.classification

end TetraStereo.Combinatorics.ContactExchange
