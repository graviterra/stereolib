import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Dynamics.PeriodicPts.Defs
import TetraStereo.KernelOnly

/-! # Mirror shifts of an oriented cyclic word

Each entry can include an entire rooted branch. The supplied involution acts
on each entry, and the allowed changes of starting site are rotations.
-/

namespace TetraStereo.Combinatorics.CyclicMirrorPeriod

variable {α : Type*}

/-- Least positive rotation fixing the indexed word. -/
noncomputable def primitivePeriod (w : List α) : ℕ :=
  Function.minimalPeriod (fun l : List α => l.rotate 1) w

private theorem iterate_rotate_one (w : List α) (n : ℕ) :
    (fun l : List α => l.rotate 1)^[n] w = w.rotate n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, List.rotate_rotate]

private theorem rotate_mod_period (w : List α) (t : ℕ) :
    w.rotate (t % primitivePeriod w) = w.rotate t := by
  rw [← iterate_rotate_one, ← iterate_rotate_one, primitivePeriod,
    Function.iterate_mod_minimalPeriod_eq]

/-- Rotations preserving the word are exactly multiples of its primitive period. -/
theorem rotate_eq_self_iff (w : List α) (t : ℕ) :
    w.rotate t = w ↔ primitivePeriod w ∣ t := by
  rw [primitivePeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change w.rotate t = w ↔ (fun l : List α => l.rotate 1)^[t] w = w
  rw [iterate_rotate_one]

/-- A rotation taking the word to its entrywise mirror squares to a period. -/
theorem mirror_shift_double_period (mirror : α → α) (inv : Function.Involutive mirror)
    (w : List α) {t : ℕ} (hit : w.rotate t = w.map mirror) :
    primitivePeriod w ∣ t + t := by
  apply (rotate_eq_self_iff w _).mp
  rw [← List.rotate_rotate, hit, ← List.map_rotate, hit, List.map_map]
  simp only [inv.comp_self, List.map_id]

/-- If any entry changes under reflection, a successful shift is exactly halfway
round the primitive period after reduction modulo that period. -/
theorem mirror_shift_half_period (mirror : α → α) (inv : Function.Involutive mirror)
    (w : List α) (moved : ∃ a ∈ w, mirror a ≠ a) {t : ℕ}
    (hit : w.rotate t = w.map mirror) :
    2 * (t % primitivePeriod w) = primitivePeriod w := by
  obtain ⟨a, member, changed⟩ := moved
  have nonempty : w ≠ [] := fun empty => by simp [empty] at member
  have periodic : Function.IsPeriodicPt (fun l : List α => l.rotate 1) w.length w := by
    change (fun l : List α => l.rotate 1)^[w.length] w = w
    rw [iterate_rotate_one, List.rotate_length]
  have pos : 0 < primitivePeriod w := periodic.minimalPeriod_pos (List.length_pos_of_ne_nil nonempty)
  let r := t % primitivePeriod w
  have inRange : r < primitivePeriod w := Nat.mod_lt _ pos
  have reduced : w.rotate r = w.map mirror := (rotate_mod_period w t).trans hit
  have nz : r ≠ 0 := by
    intro zero
    have same : w.map mirror = w.map id := by simpa [zero] using reduced.symm
    exact changed (List.map_inj_left.mp same a member)
  have divides := mirror_shift_double_period mirror inv w reduced
  exact Nat.eq_of_dvd_of_lt_two_mul (by change 2 * r ≠ 0; omega)
    (by simpa only [Nat.two_mul] using divides) (by change 2 * r < 2 * primitivePeriod w; omega)

/-- One half-period comparison decides whether any rotation realizes the mirror
of a word containing a changed entry. Evenness alone does not suffice. -/
theorem exists_mirror_shift_iff (mirror : α → α) (inv : Function.Involutive mirror)
    (w : List α) (moved : ∃ a ∈ w, mirror a ≠ a) :
    (∃ t, w.rotate t = w.map mirror) ↔
      Even (primitivePeriod w) ∧ w.rotate (primitivePeriod w / 2) = w.map mirror := by
  constructor
  · rintro ⟨t, hit⟩
    have half := mirror_shift_half_period mirror inv w moved hit
    refine ⟨⟨t % primitivePeriod w, by omega⟩, ?_⟩
    rw [show primitivePeriod w / 2 = t % primitivePeriod w by omega, rotate_mod_period, hit]
  · exact fun h => ⟨_, h.2⟩

/-- A half-turn of a common period projects to zero on a track whose repeat
count is even, and to half the track period when the repeat count is odd. -/
theorem half_period_mod_track {p : ℕ} (hp : 0 < p) (q : ℕ) :
    (p * q / 2) % p = (q % 2) * (p / 2) := by
  have split : p * q = 2 * (p * (q / 2)) + p * (q % 2) := by
    calc
      p * q = p * (2 * (q / 2) + q % 2) := by rw [Nat.div_add_mod]
      _ = _ := by rw [Nat.mul_add, Nat.mul_left_comm p 2]
  rw [split, Nat.mul_add_div (by decide : 0 < 2), Nat.mul_add_mod_self_left]
  rcases Nat.mod_two_eq_zero_or_one q with even | odd
  · simp [even]
  · simp [odd, Nat.mod_eq_of_lt (show p / 2 < p by omega)]

/-- Binary labels alternate from false at site zero. -/
def alternatingWord (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => decide (i.val % 2 = 1))

/-- On a positive even cycle the entrywise complement is reached exactly by
the odd shifts, regardless of how many complete turns the shift includes. -/
theorem alternating_mirror_iff_odd {n : ℕ} (hn : 0 < n) (even : 2 ∣ n) (t : ℕ) :
    (alternatingWord n).rotate t = (alternatingWord n).map Bool.not ↔ Odd t := by
  rw [Nat.odd_iff]
  constructor
  · intro hit
    have atZero := List.getElem_of_eq hit (i := 0) (by simpa [alternatingWord] using hn)
    simpa [List.getElem_rotate, alternatingWord, Nat.mod_mod_of_dvd _ even] using atZero
  · intro odd
    apply List.ext_getElem (by simp)
    intro i hi hj
    by_cases bit : i % 2 = 1
    · have shifted : (i + t) % 2 ≠ 1 := by omega
      simp [List.getElem_rotate, alternatingWord, Nat.mod_mod_of_dvd _ even, bit, shifted]
    · have shifted : (i + t) % 2 = 1 := by omega
      simp [List.getElem_rotate, alternatingWord, Nat.mod_mod_of_dvd _ even, bit, shifted]

/-- Order of the actual permutation of indexed sites under addition of the
shift modulo the cycle length. -/
theorem index_rotation_order {n : ℕ} (hn : n ≠ 0) (t : ℕ) :
    orderOf (AddAction.toPerm (t : ZMod n) : Equiv.Perm (ZMod n)) = n / n.gcd t := by
  calc
    _ = addOrderOf ((AddAction.toPermHom (ZMod n) (ZMod n)) (t : ZMod n)) := rfl
    _ = addOrderOf (t : ZMod n) :=
      addOrderOf_injective _ (AddAction.toPerm_injective (α := ZMod n) (β := ZMod n)) _
    _ = _ := ZMod.addOrderOf_coe t hn

/-- On an alternating word with a positive power of two sites, every rotation
realizing the mirror has the full cycle length as its permutation order. -/
theorem alternating_power_two_mirror_order (a t : ℕ)
    (hit : (alternatingWord (2 ^ (a + 1))).rotate t =
      (alternatingWord (2 ^ (a + 1))).map Bool.not) :
    orderOf (AddAction.toPerm (t : ZMod (2 ^ (a + 1))) : Equiv.Perm (ZMod (2 ^ (a + 1)))) =
      2 ^ (a + 1) := by
  have pos : 0 < 2 ^ (a + 1) := Nat.two_pow_pos _
  have even : 2 ∣ 2 ^ (a + 1) := by simp [pow_succ]
  have odd := (alternating_mirror_iff_odd pos even t).mp hit
  have coprime := odd.coprime_two_left.pow_left (a + 1)
  rw [index_rotation_order pos.ne', coprime.gcd_eq_one, Nat.div_one]

assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.alternating_mirror_iff_odd
assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.index_rotation_order
assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.alternating_power_two_mirror_order
assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.rotate_eq_self_iff
assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.mirror_shift_double_period
assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.mirror_shift_half_period
assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.exists_mirror_shift_iff
assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.half_period_mod_track

section MirrorActions

variable {G X : Type*} [Monoid G] [MulAction G X]
    {mirror : X → X} {g : G} {x : X}

/-- Any odd power of a registration that interchanges a state and its mirror
still takes the state to its mirror. Commutation is required only for that registration. -/
theorem odd_power_mirrors (inv : Function.Involutive mirror)
    (commutes : ∀ y, g • mirror y = mirror (g • y)) (hit : g • x = mirror x)
    {u : ℕ} (odd : Odd u) : g ^ u • x = mirror x := by
  have twice : g ^ 2 • x = x := by rw [pow_two, mul_smul, hit, commutes, hit, inv]
  have fixed (k : ℕ) : (g ^ 2) ^ k • x = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, twice, ih]
  obtain ⟨k, rfl⟩ := odd
  rw [pow_succ', pow_mul, mul_smul, fixed, hit]

/-- Removing the odd factor from the order of a finite-order registration
produces a registration whose order is exactly the remaining power of two. -/
theorem odd_part_power_mirrors (inv : Function.Involutive mirror)
    (commutes : ∀ y, g • mirror y = mirror (g • y)) (hit : g • x = mirror x)
    {e u : ℕ} (odd : Odd u) (factor : orderOf g = 2 ^ e * u) :
    g ^ u • x = mirror x ∧ orderOf (g ^ u) = 2 ^ e := by
  refine ⟨odd_power_mirrors inv commutes hit odd, ?_⟩
  have upos : 0 < u := odd.pos
  rw [orderOf_pow_of_dvd upos.ne' (by rw [factor]; exact dvd_mul_left _ _),
    factor, Nat.mul_div_cancel _ upos]

/-- A moved state admitting a finite-order mirror registration also admits
one of order a positive power of two, within the powers of the original registration. -/
theorem exists_power_two_mirror_registration (inv : Function.Involutive mirror)
    (commutes : ∀ y, g • mirror y = mirror (g • y)) (hit : g • x = mirror x)
    (moved : mirror x ≠ x) (finite : IsOfFinOrder g) :
    ∃ u e : ℕ, Odd u ∧ 0 < e ∧ g ^ u • x = mirror x ∧ orderOf (g ^ u) = 2 ^ e := by
  obtain ⟨e, u, odd, factor⟩ := Nat.exists_eq_two_pow_mul_odd finite.orderOf_pos.ne'
  obtain ⟨still, ord⟩ := odd_part_power_mirrors inv commutes hit odd factor
  refine ⟨u, e, odd, ?_, still, ord⟩
  by_contra! zero
  rw [show e = 0 by omega, pow_zero] at ord
  have trivial : g ^ u = 1 := orderOf_eq_one_iff.mp ord
  exact moved (by simpa [trivial] using still.symm)

end MirrorActions

assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.odd_power_mirrors
assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.odd_part_power_mirrors
assert_kernel_only TetraStereo.Combinatorics.CyclicMirrorPeriod.exists_power_two_mirror_registration

end TetraStereo.Combinatorics.CyclicMirrorPeriod
