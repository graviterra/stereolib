import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackTests

/-! # Expected-copy and cap bounds for unbounded local Pauli feedback -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {r : Bool}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

theorem PauliTest.common (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1)
    (bound : PauliLoss r n v w) (t : PauliTest r v w k x y) :
    CommonBudget (branchMass r n) k x y := by
  have m := (branchMass_pos r n).le
  have u := branchMass_le r n
  induction t with
  | stop k p lo hi => exact common_stop m u k p lo hi
  | random P p _ ih =>
    have e : Hidden.affinity P P = 1 := by
      simp [Hidden.affinity,fun z => Real.mul_self_sqrt (p.1 z),p.2]
    exact common_step (c := 0) p p m u (by simp [e]) (by simp [e]) ih
  | rows L h _ ih =>
    have a := path_dist h (fun _ e => e.1) hv
    have b := path_dist h (fun _ e => e.1) hw
    have e := bound L h
    rw [rootLoss_eq a b] at e
    have j : 1 - branchMass r n ≤ Hidden.affinity (pathTable L v) (pathTable L w) := by linarith
    exact common_step a b m u (by simpa using j) (by simpa using j) ih

theorem PauliTest.cost (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1)
    (bound : PauliLoss r n v w) (t : PauliTest r v w k x y) (s : 2/3 ≤ success x y) :
    CoinCost r n k x y := by
  have m := (branchMass_pos r n).le
  have a := (t.one hv hw bound).signal s
  have p : PauliLoss r n w v := fun L h => by rw [rootLoss_swap]; exact bound L h
  have b := ((t.reverse hv hw).one hw hv p).signal
    (by simp only [success,Result.flip] at s ⊢; linarith)
  have d := t.common hv hw bound
  have g := d.limits s
  have u := g.2.trans (mul_le_mul_of_nonneg_left (geom_le d.left.paid d.right.paid) m)
  exact ⟨a,b,g.2,u,u.trans (mul_le_mul_of_nonneg_left
    (by linarith [d.left.budget,d.right.budget]) m),g.1⟩

theorem count_scale {q : ℝ} (a : 0 ≤ q) (h : 1/24 ≤ branchMass r n * q) :
    lowerCost r * costScale r n ≤ q := by
  obtain ⟨d,_,_,u⟩ := rate_constants r
  rw [lowerCost,costScale,div_mul_div_comm,div_le_iff₀ (mul_pos u (pow_pos d n))]
  have g := mul_le_mul_of_nonneg_right (branch_mass_bounds r n).2 a
  have t := mul_le_mul_of_nonneg_right h (Bin.width_pos n).le
  unfold Bin.width at g t
  linarith only [g,t]

theorem PauliTest.scale (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1)
    (bound : PauliLoss r n v w) (t : PauliTest r v w k x y) (s : 2/3 ≤ success x y) :
    lowerCost r * costScale r n ≤ x.copies ∧
    lowerCost r * costScale r n ≤ y.copies ∧ lowerCost r * costScale r n ≤ (k:ℝ) := by
  have g := t.cost hv hw bound s
  have d := t.common hv hw bound
  have u := count_scale d.left.paid g.first
  exact ⟨u,count_scale d.right.paid g.second,u.trans d.left.budget⟩

assert_kernel_only PauliTest.common
assert_kernel_only PauliTest.cost
assert_kernel_only PauliTest.scale

end
end TetraStereo.Clar.Hidden
