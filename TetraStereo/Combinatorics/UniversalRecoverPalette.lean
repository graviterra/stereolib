import TetraStereo.Combinatorics.UniversalRecoverIntrinsic
import TetraStereo.Combinatorics.UniversalRecoverMomentBounds
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Basic

/-! # How many failed translations survive the restriction to unlike starts? -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic.Palette
open Finset

variable {G C : Type*} [AddCommGroup G] [Fintype G]

/-- A shifted coset average is invariant under any shift from the same image.
Cauchy applied to this average gives the agreement bound for one color. -/
theorem self_overlap (f : G → ℕ) (S : G →+ G) :
    (∑ a, f a)^2 ≤ ∑ a, f a * ∑ d, f (a + S d) := by
  let m (a : G) := ∑ d, f (a + S d)
  have fixed (a d : G) : m (a + S d) = m a := by
    simpa [m, map_add, add_assoc] using
      (Equiv.sum_comp (Equiv.addLeft d) (fun y => f (a + S y)))
  have total (g : G → ℕ) : (∑ a, ∑ d, g (a + S d)) = Fintype.card G * ∑ a, g a := by
    rw [sum_comm]
    have shift (d : G) : ∑ a, g (a + S d) = ∑ a, g a :=
      Equiv.sum_comp (Equiv.addRight (S d)) g
    simp [shift]
  have first : ∑ a, m a = Fintype.card G * ∑ a, f a := total f
  have second : ∑ a, (m a)^2 = Fintype.card G * ∑ a, f a * m a := by
    rw [← total (fun a => f a * m a)]
    apply sum_congr rfl
    intro a _
    simp only [fixed, ← sum_mul, pow_two]
    rfl
  have cs : (∑ a, m a)^2 ≤ Fintype.card G * ∑ a, (m a)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1) m
  rw [first,second,mul_pow,← mul_assoc,← sq] at cs
  exact Nat.le_of_mul_le_mul_left cs (pow_pos Fintype.card_pos 2)

variable [DecidableEq C] (w : G → C)

def allFails (S : G →+ G) := ∑ d, ∑ a, if w a ≠ w (a + S d) then 1 else 0

def kept (T : G →+ G) :=
  ∑ d, ∑ a, if w a ≠ w (a+d) ∧ w a ≠ w (a + T d) then 1 else 0

def rainbow (T : G →+ G) :=
  ∑ d, ∑ a, if w a ≠ w (a+d) ∧ w a ≠ w (a + T d) ∧ w (a+d) ≠ w (a + T d)
    then 1 else 0

private theorem triangle (a b c : C) :
    2*(if a ≠ b ∧ a ≠ c then 1 else 0) + (if b ≠ c then 1 else 0) =
    (if a ≠ b then 1 else 0) + (if a ≠ c then 1 else 0) +
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) := by
  by_cases x : a = b
  · simp [x]
  by_cases y : a = c
  · subst c
    simp [x,Ne.symm x]
  by_cases z : b = c <;> simp [x,y,z]

theorem balance (T : G →+ G) :
    2 * kept w T + allFails w (T - AddMonoidHom.id G) =
      allFails w (AddMonoidHom.id G) + allFails w T + rainbow w T := by
  unfold kept allFails rainbow
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  let f (a : G) := if w a ≠ w (a + (T - AddMonoidHom.id G) d) then 1 else 0
  have shift : ∑ a, f (a+d) = ∑ a, f a := Equiv.sum_comp (Equiv.addRight d) f
  unfold f at shift
  rw [← shift,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have eq : a + d + (T - AddMonoidHom.id G) d = a + T d := by
    rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply]
    abel
  rw [eq,AddMonoidHom.id_apply]
  exact triangle _ _ _

variable [Fintype C]

private def flag (c : C) (a : G) : ℕ := if w a = c then 1 else 0

private theorem partition (S : G →+ G) :
    (∑ c, ∑ a, flag w c a * ∑ d, flag w c (a + S d)) + allFails w S =
      Fintype.card G * Fintype.card G := by
  simp only [mul_sum]
  rw [sum_comm,allFails,sum_comm (f := fun d a => if w a ≠ w (a + S d) then 1 else 0),
    ← sum_add_distrib]
  have step (a : G) :
      (∑ c, ∑ d, flag w c a * flag w c (a + S d)) +
      (∑ d, if w a ≠ w (a + S d) then 1 else 0) = ∑ _ : G, (1 : ℕ) := by
    rw [sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases h : w a = w (a + S d) <;> simp [flag,h]
  simp only [step]
  simp

/-- Among all subgroups sampled by endomorphisms the unrestricted test
has the largest number of disagreements. -/
theorem maximal (S : G →+ G) : allFails w S ≤ allFails w (AddMonoidHom.id G) := by
  have bound (c : C) :
      (∑ a, flag w c a * ∑ d, flag w c (a + AddMonoidHom.id G d)) ≤
        ∑ a, flag w c a * ∑ d, flag w c (a + S d) := by
    have shift (a : G) : ∑ d, flag w c (a + d) = ∑ d, flag w c d :=
      Equiv.sum_comp (Equiv.addLeft a) (flag w c)
    simp only [AddMonoidHom.id_apply,shift,← sum_mul,← pow_two]
    exact self_overlap (flag w c) S
  have le := sum_le_sum (s := univ) (fun c _ => bound c)
  have h := partition w S
  have h' := partition w (AddMonoidHom.id G)
  omega

/-- With any finite palette, at least half of all translation failures are
visible even after discarding every launch between like colors. -/
theorem retention (T : G →+ G) :
    allFails w T ≤ 2 * kept w T ∧ kept w T ≤ allFails w T := by
  constructor
  · have h := maximal w (T - AddMonoidHom.id G)
    have b := balance w T
    omega
  unfold kept allFails
  apply sum_le_sum
  intro d _
  apply sum_le_sum
  intro a _
  split_ifs with h h' h' <;> simp_all

assert_kernel_only self_overlap
assert_kernel_only balance
assert_kernel_only maximal
assert_kernel_only retention

end Intrinsic.Palette
end TetraStereo.Combinatorics.Universal.Recover
