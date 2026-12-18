import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredGeom

/-! # Paying exactly once on the first use of a copy -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {V Z R : Type*} [Fintype V] [DecidableEq V] [Fintype Z] (g : Game V Z R)
  {A B : V → Bool} {F G : V → Z → R} {y : V → Z} {pad : Z} {k : ℕ}

def fresh (A : V → Bool) : ℕ := if A = (fun _ => false) then 1 else 0
def charge (A B : V → Bool) := fresh A - fresh B

omit [Fintype V] [DecidableEq V] in
theorem not_yet (u : Extends A B) (h : B = (fun _ => false)) : A = (fun _ => false) := by
  subst B
  funext i
  exact Bool.eq_false_iff.mpr (fun t => Bool.false_ne_true (u i t))

omit [DecidableEq V] in
theorem fresh_balance (u : Extends A B) : fresh A = charge A B + fresh B := by
  have h : fresh B ≤ fresh A := by
    by_cases e : B = (fun _ => false)
    · rw [not_yet u e,e]
    simp [fresh,e]
  exact (Nat.sub_add_cancel h).symm

def Game.reserve (k : ℕ) (pad : Z) (A : V → Bool) (F : V → Z → R) (y : V → Z) :=
  if A = (fun _ => false) then g.mass false pad A F y else g.future k pad A F y

theorem Game.reserve_ge (k : ℕ) (pad : Z) (A : V → Bool) (y : V → Z) (f : g.ok F) :
    0 ≤ g.reserve k pad A F y := by
  rw [reserve]
  split
  · exact g.mass_ge _ _ _ _ f
  exact g.future_ge _ _ _ _ f

theorem Game.reserve_upper (k : ℕ) (pad : Z) (A : V → Bool) (y : V → Z) (f : g.ok F) :
    g.reserve k pad A F y ≤ geom (g.mass false pad A F y) (g.mass true pad A F y) := by
  rw [reserve]
  split
  · next h =>
    rw [h,g.empty_mass _ _ _ f,g.empty_mass _ _ _ f]
    split <;> simp [geom]
  exact g.future_upper _ _ _ _ f

theorem Game.reserve_step (k : ℕ) (pad : Z) (y : V → Z) (f : g.ok F) (u : Extends A B)
    (a : g.ok G) (e : ∀ i, A i = true → G i = F i) :
    (1-g.δ)^charge A B * g.reserve (k+1) pad A F y ≤
      ∑ z ∈ Batch.segment pad A y, g.reserve k pad B G z := by
  by_cases h : B = (fun _ => false)
  · have m := g.step false pad y f u a e
    simpa only [reserve,if_pos h,if_pos (not_yet u h),charge,fresh,Nat.sub_self,pow_zero,
      one_mul] using m.symm.le
  have m := g.future_step k pad y u a e
  simp only [reserve,if_neg h,charge,fresh,Nat.sub_zero]
  by_cases s : A = (fun _ => false)
  · rw [if_pos s,if_pos s,pow_one]
    subst A
    exact (g.future_start _ _ _ f).trans m
  rw [if_neg s,if_neg s,pow_zero,one_mul]
  exact m

assert_kernel_only fresh_balance
assert_kernel_only Game.reserve_upper
assert_kernel_only Game.reserve_step

end Stored

end
end TetraStereo.Clar.Hidden
