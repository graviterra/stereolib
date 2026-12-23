import TetraStereo.Engine.RingRotorSplitMatrixRotAe

/-! # Joining a prescribed physical prefix and a restarted suffix -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)

open GaussianBound
open Split.Storage (Class white_volume)
open Split.Storage.Device (putRow put_meas)


def path (q : Noise) := kick q
def stitch (n : ℕ) (q : Noise) (r : Record (Fin 2)) (j : ℕ) :=
  if j < n then path q j else r (j-n)
def state (S : Model (Fin 2)) (x : Phase (Fin 2)) (n : ℕ) (q : Noise) :=
  S.rewind x (path q) n

lemma stitch_meas (n : ℕ) (q : Noise) : Measurable (stitch n q) := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold stitch
  split <;> fun_prop

theorem steer_head (x : Phase (Fin 2)) (n : ℕ) (q w : Noise) (j : ℕ) (hj : j < n) :
    S.positions x (steering S x q w n) j = path q j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [steering,forceOne]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
    · refine Eq.trans ?_ (ih h)
      exact congrArg Prod.fst (causal (S:=S) x (j+1) _ _ (fun i k hk => by
        simp [poke,show k ≠ n by omega]))
    · rw [poke_position,add_sub_cancel]
      rfl

theorem steer_tail (x : Phase (Fin 2)) (n : ℕ) (q w : Noise) (i : Fin 2) (j : ℕ) (hj : n ≤ j) :
    steering S x q w n (i,j) = w (i,j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [steering,forceOne,poke,show j ≠ n by omega,ih (by omega)]

lemma rewind_same (x : Phase (Fin 2)) (n : ℕ) {u v : Record (Fin 2)}
    (he : ∀ j < n, u j = v j) : S.rewind x u n = S.rewind x v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rewind,rewind,ih (fun i hi => he i (by omega)),he n (by omega)]

theorem stitch_eq (x : Phase (Fin 2)) (n : ℕ) (q w : Noise) :
    S.positions x (steering S x q w n) =
      stitch n q ((later S n).positions (state S x n q) (dropBath n w)) := by
  let u := steering S x q w n
  have hv : dropBath n w = dropBath n u := by
    funext j; exact (steer_tail x n q w j.1 (n+j.2) (by omega)).symm
  have hu : state S x n q = S.orbit x u n := by
    rw [← S.rewind_positions x u n]
    exact rewind_same x n (fun j hj => (steer_head x n q w j hj).symm)
  funext j
  unfold stitch
  split
  · exact steer_head _ _ _ _ _ (by assumption)
  · rename_i h
    rw [hu,hv,restart_positions,Nat.add_sub_of_le (le_of_not_gt h)]

theorem level_state (x : Phase (Fin 2)) (n : ℕ) (q : Noise) :
    level H L n (state S x n q) = L (S.u x) + ∑ j ∈ range n, line H L j (path q j) :=
  H.scalar_level x (path q) L n

assert_kernel_only stitch_eq
assert_kernel_only level_state
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
