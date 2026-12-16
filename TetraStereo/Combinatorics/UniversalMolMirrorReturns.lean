import TetraStereo.Combinatorics.UniversalMolMirrorSeven
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# An incidence double count for words of every length

A point and its image lie on one common line, or three if fixed.
Count the same triples by lines. The dual count is identical. Apply
this argument also to arbitrary repetitions of a given word.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
open Gate

variable {p q r s : Equiv.Perm Sheet}

theorem Compatible.inverse (h : Compatible p q) : Compatible p.symm q.symm := by
  intro i l
  simpa using (h (p.symm i) (q.symm l)).symm

theorem Compatible.then_map (h : Compatible p q) (k : Compatible r s) :
    Compatible (p.trans r) (q.trans s) :=
  fun i l => (k (p i) (q l)).trans (h i l)

theorem Compatible.pow (h : Compatible p q) (n : ℕ) : Compatible (p^n) (q^n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact h.then_map ih

def step (dual : Bool) (g : Gate × Bool) :=
  if g.2 then (route dual g.1).symm else route dual g.1

def walk (dual : Bool) : List (Gate × Bool) → Equiv.Perm Sheet
  | [] => Equiv.refl _
  | g :: t => (step dual g).trans (walk dual t)

theorem admissible (w : List (Gate × Bool)) :
    Compatible (walk false w) (walk true w) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons g t ih =>
    apply Compatible.then_map _ ih
    rcases g with ⟨g,_|_⟩
    · exact preserves g
    exact (preserves g).inverse

set_option maxHeartbeats 2000000 in
private theorem by_point : ∀ i j : Sheet,
    (∑ l : Sheet, incident i l * incident j l) = 1 + 2 * (if j = i then 1 else 0) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem by_line : ∀ l m : Sheet,
    (∑ i : Sheet, incident i l * incident i m) = 1 + 2 * (if m = l then 1 else 0) := by
  decide +kernel

def returns (p : Equiv.Perm Sheet) := ∑ i : Sheet, if p i = i then (1:ℕ) else 0

theorem Compatible.count (h : Compatible p q) : returns p = returns q := by
  have left : (∑ i : Sheet, ∑ l : Sheet, incident i l * incident (p i) l) =
      (∑ l : Sheet, ∑ i : Sheet, incident i l * incident i (q l)) := by
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp q (fun l => ∑ i : Sheet, incident i l * incident (p i) l)]
    simp only [h _ _,mul_comm]
  simp only [by_point,by_line,Finset.sum_add_distrib,← Finset.mul_sum] at left
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel left)

theorem every_power (w : List (Gate × Bool)) (k : ℕ) :
    returns ((walk false w)^k) = returns ((walk true w)^k) :=
  ((admissible w).pow k).count

assert_kernel_only admissible
assert_kernel_only Compatible.count
assert_kernel_only every_power
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

