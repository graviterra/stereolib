import TetraStereo.Combinatorics.UniversalFlipRuntimeLocked

/-!
# Checking rational Cartesian endpoints

A squared separation costs three subtractions, three multiplications
and two additions. Assemble six into one record, then check both
componentwise inequalities. This rejects endpoints outside the box
even when a lock test on its own would return a Boolean answer.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

open HexagonStrip HexagonCage.Runtime

abbrev QVec := Fin 3 → ℚ
abbrev QPose := Fin 4 → QVec

noncomputable def cart (p : QPose) : Pose :=
  fun i => WithLp.toLp 2 fun k => (p i k : ℝ)

def orderedM (x y : Six) : Meter Bool :=
  let row := fun a b : ℚ => unitOp (decide (a ≤ b))
  ((row x.ab y.ab).and ((row x.ac y.ac).and (row x.ad y.ad))).and
    ((row x.bc y.bc).and ((row x.bd y.bd).and (row x.cd y.cd)))

theorem orderedM_iff (x y : Six) :
    (orderedM x y).out = true ↔ ∀ i j, x.table i j ≤ y.table i j := by
  simp only [orderedM,unitOp,Meter.and,Meter.both,Bool.and_eq_true,decide_eq_true_eq]
  simp [Fin.forall_fin_succ,Six.table]
  tauto

theorem orderedM_steps (x y : Six) : (orderedM x y).steps = 11 := rfl

private def gapM (u v : QVec) :=
  let term := fun i => (unitOp (u i - v i)).localOp fun a => a*a
  ((term 0).both (term 1) (· + ·)).both (term 2) (· + ·)

private theorem gapM_real (p : QPose) (i j : Fin 4) :
    ((gapM (p i) (p j)).out : ℝ) = lengths (cart p) i j := by
  rw [lengths,← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [cart,Fin.sum_univ_succ,gapM,Meter.localOp,Meter.both,unitOp]
  ring

def lengthsM (p : QPose) : Meter Six :=
  (gapM (p 0) (p 1)).next fun ab =>
  (gapM (p 0) (p 2)).next fun ac =>
  (gapM (p 0) (p 3)).next fun ad =>
  (gapM (p 1) (p 2)).next fun bc =>
  (gapM (p 1) (p 3)).next fun bd =>
  (gapM (p 2) (p 3)).localOp fun cd => Six.mk ab ac ad bc bd cd

theorem lengthsM_table (p : QPose) : (lengthsM p).out.table = lengths (cart p) := by
  have z := (lengths_clean (cart p)).2
  have symm := (lengths_clean (cart p)).1
  apply funext
  refine fun i => funext (fun j => ?_)
  simp only [lengthsM,Meter.next,Meter.localOp,Six.table]
  fin_cases i <;> fin_cases j <;> simp [gapM_real,z] <;> exact symm _ _


theorem lengthsM_steps (p : QPose) : (lengthsM p).steps = 54 := rfl

def fitsM (lo hi : Six) (p : QPose) : Meter Bool :=
  (lengthsM p).next fun s => (orderedM lo s).and (orderedM s hi)

theorem fitsM_iff (lo hi : Six) (p : QPose) :
    (fitsM lo hi p).out = true ↔ cart p ∈ region lo.table hi.table := by
  simp only [fitsM,Meter.next,Meter.and,Meter.both,Bool.and_eq_true,orderedM_iff,lengthsM_table]
  exact ⟨fun h i j => ⟨h.1 i j,h.2 i j⟩,
    fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩⟩

theorem fitsM_steps (lo hi : Six) (p : QPose) : (fitsM lo hi p).steps = 78 := rfl

assert_kernel_only orderedM_iff
assert_kernel_only orderedM_steps
assert_kernel_only lengthsM_table
assert_kernel_only lengthsM_steps
assert_kernel_only fitsM_iff
assert_kernel_only fitsM_steps

end TetraStereo.Combinatorics.Universal.Flip
