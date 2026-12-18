import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteTests

/-! # A common copy lower bound for all allowed mixtures of schedules -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

def barrier := max Batch.threshold Route.bound

theorem barrier_pos : 0 < barrier := Batch.threshold_pos.trans_le (le_max_left _ _)
theorem barrier_lt : barrier < 1 := max_lt Batch.threshold_lt Route.bound_lt

theorem Layout.limited_protocol {J : Type*} [Fintype J] (l : Layout I J n) (pos : 0 < n)
    (t : LimitedTest (l.cat false) (l.cat true) k x y) : Budget (barrier ^ n) k x y := by
  have d := pow_nonneg barrier_pos.le n
  have e := pow_le_one₀ barrier_pos.le barrier_lt.le (n := n)
  have a : Batch.threshold ^ n ≤ barrier ^ n :=
    pow_le_pow_left₀ Batch.threshold_pos.le (le_max_left _ _) _
  have b : Route.bound ^ n ≤ barrier ^ n :=
    pow_le_pow_left₀ Route.bound_pos.le (le_max_right _ _) _
  induction t with
  | stop k p lo hi =>
    have ok : Proper k ⟨p,0⟩ := ⟨lo,hi,le_rfl,Nat.cast_nonneg _⟩
    refine ⟨ok,ok,?_,?_,?_⟩
    · simpa using pow_le_one₀ (sub_nonneg.mpr e) (sub_le_self 1 d) (n := k)
    · simp
    simp
  | random P p _ ih => exact random_step p d e ih
  | rows _ h _ ih =>
    exact observe_step (batchTable_dist h (l.energy pos false))
      (batchTable_dist h (l.energy pos true)) d e ((l.batch_frames h).trans a) ih
  | effects _ h _ ih =>
    exact observe_step (batchRecord_dist h (l.energy pos false))
      (batchRecord_dist h (l.energy pos true)) d e ((l.batch_povm h).trans a) ih
  | realRows _ h _ ih =>
    exact observe_step (path_dist h (fun _ g => g.1) (l.energy pos false))
      (path_dist h (fun _ g => g.1) (l.energy pos true)) d e ((l.real_frames h).trans b) ih
  | pauli _ h _ ih =>
    exact observe_step (path_dist h (fun _ => pauli_unit) (l.energy pos false))
      (path_dist h (fun _ => pauli_unit) (l.energy pos true)) d e ((l.pauli_frames h).trans b) ih
  | realEffects _ h _ ih =>
    exact observe_step (pathRecord_dist h (l.energy pos false))
      (pathRecord_dist h (l.energy pos true)) d e ((l.real_effects h).trans b) ih

assert_kernel_only barrier_pos
assert_kernel_only barrier_lt
assert_kernel_only Layout.limited_protocol

end
end TetraStereo.Clar.Hidden
