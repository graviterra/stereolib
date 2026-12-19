import TetraStereo.Combinatorics.UniversalRingFlexLink
import Mathlib.GroupTheory.Perm.Basic

/-!
# Normal form for site permutations on the labelled cycle

Once a permutation chooses a direction at the first step, injectivity
excludes turning back at every subsequent step. The two orientations
give two rows of powers in the convention used by the difference basis.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex

private theorem forward {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (g : ZMod n → ZMod n) (inj : Function.Injective g)
    (path : ∀ i, g i + 1 = g (i+1) ∨ g (i+1) + 1 = g i)
    (first : g 0 + 1 = g 1) : ∀ i, g i = g 0 + i := by
  have walk (k : ℕ) : g k = g 0 + (k : ZMod n) ∧ g k + 1 = g ((k : ZMod n)+1) := by
    induction k with
    | zero => simpa using first
    | succ k prev =>
      rw [Nat.cast_succ]
      refine ⟨by rw [← prev.2,prev.1,add_assoc],?_⟩
      rcases path ((k : ZMod n)+1) with step | back
      · exact step
      have clash := inj (add_right_cancel (back.trans prev.2.symm))
      rw [add_assoc] at clash
      have z : (1 : ZMod n) + 1 = 0 := add_left_cancel (clash.trans (add_zero _).symm)
      have dvd := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa [one_add_one_eq_two] using z)
      exact ((by omega : ¬n ≤ 2) (Nat.le_of_dvd (by decide) dvd)).elim
  exact fun i => by simpa only [ZMod.natCast_zmod_val] using (walk i.val).1

theorem cycle_form {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    ∃ r s : Equiv.Perm (ZMod n), ∀ g : Equiv.Perm (ZMod n),
      (∀ i j, cycle i j → cycle (g i) (g j)) →
      ∃ j : ℕ, j < n ∧ (g = r^j ∨ g = s * r^j) := by
  let r : Equiv.Perm (ZMod n) := Equiv.addRight 1
  let s : Equiv.Perm (ZMod n) := Equiv.neg _
  have shift (j : ℕ) (i : ZMod n) : (r^j) i = i + (j : ZMod n) := by
    induction j with
    | zero => simp
    | succ j prev =>
      rw [pow_succ',Equiv.Perm.mul_apply,prev,Nat.cast_succ,← add_assoc]
      rfl
  refine ⟨r,s,?_⟩
  intro g adj
  have path (i : ZMod n) : g i + 1 = g (i+1) ∨ g (i+1) + 1 = g i :=
    (adj i (i+1) (Or.inr rfl)).symm.imp Eq.symm eq_sub_iff_add_eq.mp
  rcases path 0 with first | last
  · have go := forward hn g g.injective path (by simpa using first)
    refine ⟨(g 0).val,(g 0).val_lt,.inl (Equiv.ext fun i => ?_)⟩
    rw [go i,shift,ZMod.natCast_zmod_val,add_comm]
  have rev {x y : ZMod n} (e : x+1 = y) : -y+1 = -x := by
    rw [← e,neg_add,neg_add_cancel_right]
  have go := forward hn (fun i => -g i) (fun _ _ e => g.injective (neg_injective e))
    (fun i => (path i).symm.imp rev rev) (by simpa using rev last)
  refine ⟨(-g 0).val,(-g 0).val_lt,.inr (Equiv.ext fun i => ?_)⟩
  rw [Equiv.Perm.mul_apply,shift,ZMod.natCast_zmod_val]
  change g i = -(i + -g 0)
  exact neg_injective (by rw [neg_neg,add_comm]; exact go i)

assert_kernel_only cycle_form

end TetraStereo.Combinatorics.RingBoundary.Flex
