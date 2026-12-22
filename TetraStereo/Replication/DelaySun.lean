import TetraStereo.Replication.DelaySunGraph
import TetraStereo.Replication.GraphOptimum

/-!
# The path minimum on the 3-sun

The lower bound counts just the paths of lengths zero, one and two.
All 512 ways to orient the nine edges obey this bound, even if cyclic.
The attaining order has no paths of length three.
-/
namespace Replication.GraphMargin.DelaySun
open Finset

private def toll (b : Bool) (n : ℕ) : ℕ := if b then 2*n else 0

/-- The nine bits direct edges 02,03,12,14,23,24,34,35,45.
A true bit directs its edge towards the smaller label. -/
private def twoSteps (a b c d e g h j k : Bool) : ℕ :=
  let x₀ := 1 + (toll a 1 + toll b 1)
  let x₁ := 1 + (toll c 1 + toll d 1)
  let x₂ := 1 + (toll (!a) 1 + (toll (!c) 1 + (toll e 1 + toll g 1)))
  let x₃ := 1 + (toll (!b) 1 + (toll (!e) 1 + (toll h 1 + toll j 1)))
  let x₄ := 1 + (toll (!d) 1 + (toll (!g) 1 + (toll (!h) 1 + toll k 1)))
  let x₅ := 1 + (toll (!j) 1 + toll (!k) 1)
  let y₀ := 1 + (toll a x₂ + toll b x₃)
  let y₁ := 1 + (toll c x₂ + toll d x₄)
  let y₂ := 1 + (toll (!a) x₀ + (toll (!c) x₁ + (toll e x₃ + toll g x₄)))
  let y₃ := 1 + (toll (!b) x₀ + (toll (!e) x₂ + (toll h x₄ + toll j x₅)))
  let y₄ := 1 + (toll (!d) x₁ + (toll (!g) x₂ + (toll (!h) x₃ + toll k x₅)))
  let y₅ := 1 + (toll (!j) x₃ + toll (!k) x₄)
  y₀ + (y₁ + (y₂ + (y₃ + (y₄ + y₅))))

set_option maxHeartbeats 1600000 in
private theorem orientations : ∀ a b c d e g h j k, 44 ≤ twoSteps a b c d e g h j k := by
  decide +kernel

private def extend (f x : Fin 6 → ℕ) (i : Fin 6) : ℕ :=
  1 + ∑ j, if f j < f i then graph.q i j * x j else 0

private theorem extend_le (f x : Fin 6 → ℕ) (hx : ∀ i, x i ≤ paths graph f i)
    (i : Fin 6) : extend f x i ≤ paths graph f i := by
  rw [paths]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  by_cases e : f j < f i
  · rw [dif_pos e,if_pos e]
    exact Nat.mul_le_mul_left _ (hx j)
  · simp [e]

set_option maxHeartbeats 1000000 in
theorem path_lower (f : Fin 6 → ℕ) (hf : Function.Injective f) :
    44 ≤ ∑ i, paths graph f i := by
  have h := extend_le f _ (extend_le f (fun _ => 1) (fun i => by rw [paths]; exact Nat.le_add_right _ _))
  refine le_trans ?_ (sum_le_sum (fun i _ => h i))
  have swap (i j : Fin 6) (ne : i ≠ j) : (¬ f j < f i) ↔ f i < f j := by
    have := hf.ne ne
    omega
  have nd (p : Prop) [Decidable p] : (!decide p) = true ↔ ¬p := by simp
  simpa only [twoSteps,toll,extend,sum_six,graph,Matrix.cons_val,
      zero_mul,ite_self,zero_add,add_zero,decide_eq_true_eq,nd,
      swap 0 2 (by decide),swap 0 3 (by decide),swap 1 2 (by decide),
      swap 1 4 (by decide),swap 2 3 (by decide),swap 2 4 (by decide),
      swap 3 4 (by decide),swap 3 5 (by decide),swap 4 5 (by decide)]
    using orientations (decide (f 2 < f 0)) (decide (f 3 < f 0)) (decide (f 2 < f 1))
      (decide (f 4 < f 1)) (decide (f 3 < f 2)) (decide (f 4 < f 2))
      (decide (f 4 < f 3)) (decide (f 5 < f 3)) (decide (f 5 < f 4))

theorem path_value : (∑ i, paths graph order i) = 44 := by
  let x : Fin 6 → ℕ := ![1,3,21,5,1,13]
  have he : ∀ i, extend order x i = x i := by
    simp only [extend,sum_six]
    decide +kernel
  have hx (i : Fin 6) : paths graph order i = x i := by
    induction i using (measure order).wf.induction with
    | h i ih =>
      rw [paths,← he i]
      apply congrArg (1 + ·)
      apply sum_congr rfl
      intro j _
      by_cases e : order j < order i
      · rw [dif_pos e,if_pos e,ih j e]
      · simp [e]
  simp only [hx, sum_six]
  decide +kernel

/-- The activation totals pass the static tests at a cost strictly
below the path minimum. This does not exhibit a legal gain table. -/
theorem gap : Cheapest graph order ∧ (∑ i, paths graph order i) = 44 ∧
    (∑ i, (1 + ∑ j, transfers i j)) < ∑ i, paths graph order i := by
  have hi : ∀ i j, order i = order j → i = j := by decide +kernel
  refine ⟨⟨fun i j => hi i j,fun f hf => path_value.trans_le (path_lower f hf)⟩,
    path_value,?_⟩
  rw [certificate.2.1,path_value]
  decide

#print axioms path_lower
#print axioms path_value
#print axioms gap
end Replication.GraphMargin.DelaySun
