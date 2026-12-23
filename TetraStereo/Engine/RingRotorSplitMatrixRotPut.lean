import TetraStereo.Engine.RingRotorSplitMatrixRotForce

/-! # Forcing the first m physical positions independently of the untouched tail -/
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


abbrev W := white (Fin 2 × ℕ)

def steering (S : Model (Fin 2)) (x : Phase (Fin 2)) (q : Noise) (w : Noise) : ℕ → Noise
  | 0 => w
  | n+1 => forceOne S x n (steering S x q w n) (Split.Storage.unpack q n)

theorem steer_meas (x : Phase (Fin 2)) (n : ℕ) :
    Measurable (fun t : Noise × Noise => steering S x t.1 t.2 n) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have hv := (forceOne_meas S x n).comp
      (ih.prodMk (show Measurable (fun t : Noise × Noise => Split.Storage.unpack t.1 n) by
        unfold Split.Storage.unpack; fun_prop))
    simpa only [Function.uncurry,Function.comp_def,steering] using hv

lemma steer_causal (x : Phase (Fin 2)) (n : ℕ) (q z w : Noise)
    (he : ∀ i j, j < n → q (i,j) = z (i,j)) :
    steering S x q w n = steering S x z w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steering,steering,ih (fun i j hj => he i j (Nat.lt_succ_of_lt hj))]
    have ht : Split.Storage.unpack q n = Split.Storage.unpack z n :=
      funext fun i => he i n (Nat.lt_succ_self _)
    rw [ht]

theorem steer_put (x : Phase (Fin 2)) (n : ℕ) (q w : Noise) (v : Lab) :
    steering S x (putRow n (q,v)) w (n+1) = forceOne S x n (steering S x q w n) v := by
  rw [steering,steer_causal x n (putRow n (q,v)) q w (fun i j hj => by simp [putRow,hj.ne])]
  have he : Split.Storage.unpack (putRow n (q,v)) n = v := by
    funext i; simp [Split.Storage.unpack,putRow]
  rw [he]

lemma redraw_row (n : ℕ) : (W.prod (white (Fin 2))).map (putRow n) = W := by
  refine Split.Storage.Device.resample _ _ (fun q => Split.Storage.unpack q n) _
    (Split.Storage.white_row n) (by unfold Split.Storage.unpack; fun_prop) (put_meas n) ?_
  have he : (fun t : Noise × Noise => putRow n (t.1,Split.Storage.unpack t.2 n)) =
      Split.Storage.refresh (fun j : Fin 2 × ℕ => j.2 ≠ n) := by
    funext w j
    rcases j with ⟨i,k⟩
    by_cases h : k = n <;> simp [putRow,Split.Storage.refresh,Split.Storage.unpack,h]
  rw [he]
  exact Split.Storage.redraw _

assert_kernel_only steer_meas
assert_kernel_only steer_put
assert_kernel_only redraw_row
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
