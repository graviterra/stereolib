import TetraStereo.Combinatorics.UniversalMolClarTorCostCancel

/-! # A completed law on the common-dimer sector

The completion uses the first P bond as a marker. It changes
weights only on P, is nonnegative, and is symmetric under a set
of dimer flips independent of the measured state.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Circle (pStar qStar rStar)
variable {h i n : ℕ}
open Support (flipAt flipEquiv flip_here flip_away flip_twice)
variable {j : Fin h} {a b : J} {x : Torus.State h}

theorem pq_separate : ∀ a, pStar a ≠ qStar a := by decide +kernel

theorem breaks (m : bondOK j pStar a x) :
    ¬bondOK j pStar a (flipAt (right j a) x) := by
  rw [bondOK] at m
  rw [bondOK,flip_away (by simp [left,right]),flip_here,m,Bool.not_not]
  cases x (right j a) <;> decide

theorem broken_right (v : ¬bondOK j pStar b x) (t : b ≠ a) :
    ¬bondOK j pStar b (flipAt (right j a) x) := by
  rw [bondOK,flip_away (by simp [left,right]),flip_away (by simp [right,t])]
  exact v

theorem broken_left (v : ¬bondOK j pStar b x) (t : pStar b ≠ qStar a) :
    ¬bondOK j pStar b (flipAt (left j (qStar a)) x) := by
  rw [bondOK,flip_away (by simp [left,t]),flip_away (by simp [left,right])]
  exact v

variable {A : Ens (Torus.State h) i} {p : Weight h}

theorem mark_change (w : Balance A) (g : Broad j (law A)) (u : fixed j x)
    (d : ¬obeys j pStar x) (m : bondOK j pStar 0 x) : law A (toggle j 0 x) = law A x := by
  obtain ⟨b,n⟩ := not_forall.mp d
  have v : b ≠ 0 := fun e => n (e.symm ▸ m)
  exact toggle_from_right w g common0 u ⟨b,0,v,broken_right n v,breaks m⟩

theorem safe_change (w : Balance A) (g : Broad j (law A)) (u : fixed j x)
    (m : ¬bondOK j pStar 0 x) (t : safe a) : law A (toggle j a x) = law A x := by
  have n := Ne.symm t.2.1
  by_cases e : bondOK j pStar a x
  · exact toggle_from_right w g t.1 u ⟨0,a,n,broken_right m n,breaks e⟩
  exact toggle_from_left w g t.1 u
    ⟨0,a,n,broken_left m (by rw [p0];exact Ne.symm t.2.2),broken_left e (pq_separate a)⟩

def fill (j : Fin h) (p : Weight h) : Weight h := fun x =>
  if fixed j x then
    if bondOK j pStar 0 x then p (toggle j 0 x) else p x
  else 0

theorem fill_nonneg (g : ∀ x, 0 ≤ p x) (j : Fin h) (x) : 0 ≤ fill j p x := by
  unfold fill
  split_ifs <;> simp [g]

theorem fill_fixed (m : fill j p x ≠ 0) : fixed j x :=
  by_contra fun n => m (by simp [fill,n])

theorem fill_keep (w : Balance A) (g : Broad j (law A)) (d : ¬obeys j pStar x) :
    fill j (law A) x = law A x := by
  rw [fill]
  split
  next u =>
    split
    next m => exact mark_change w g u d m
    · rfl
  next u =>
    exact Eq.symm (by_contra fun n => u ((g x n).resolve_left d))

theorem fill_mark (j : Fin h) (p : Weight h) (x) : fill j p (toggle j 0 x) = fill j p x := by
  simp only [fill,toggle_fixed,toggle_mark,toggle_twice]
  by_cases e : bondOK j pStar 0 x <;> simp [e]

theorem fill_safe (w : Balance A) (g : Broad j (law A)) (t : safe a) (x) :
    fill j (law A) (toggle j a x) = fill j (law A) x := by
  simp only [fill,toggle_fixed,mark_fixed t]
  by_cases u : fixed j x
  · rw [if_pos u,if_pos u]
    by_cases m : bondOK j pStar 0 x
    · rw [if_pos m,if_pos m,toggle_commute]
      exact safe_change w g ((toggle_fixed _ _ _).mpr u) (fun n => (toggle_mark _ _).mp n m) t
    exact (if_neg m).trans ((safe_change w g u m t).trans (if_neg m).symm)
  rw [if_neg u,if_neg u]

theorem fill_branch (e : Exact j p) (m : fill j p x ≠ 0) : branchOK j x := by
  have u := fill_fixed m
  rw [fill,if_pos u] at m
  by_cases v : bondOK j pStar 0 x
  · rw [if_pos v] at m
    exact (toggle_branch common0).mp ((e _ m).resolve_left fun g => (toggle_mark _ _).mp (g 0) v)
  rw [if_neg v] at m
  exact (e _ m).resolve_left fun g => v (g 0)

assert_kernel_only fill_keep
assert_kernel_only fill_safe
assert_kernel_only fill_branch
end
end TetraStereo.Clar.TorCost.Locality
