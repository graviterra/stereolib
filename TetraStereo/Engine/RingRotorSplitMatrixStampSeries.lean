import TetraStereo.Engine.RingRotorSplitMatrixStampPhysical

/-! # Phase at the infimum of a schedule of position readings -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Stamp

variable {ι : Type}

open TetraStereo.Engine.RingSaddle
open Missing Missing.OU Wiener

def Accumulates (u : ℕ → ℝ) := ∀ ε > 0, ∃ n, 0 < u n ∧ u n < ε

def samples (u : ℕ → ℝ) (y : Missing.OU.Path) (n : ℕ) := (y (u n)).1

def mark (t : ℝ) (u : ℕ → ℝ) (y : ℕ → ℝ) (n : ℕ) : ℝ × (Unit → ℝ) :=
  (t + max (u n) 0, fun _ => y n)

def readState (t : ℝ) (u : ℕ → ℝ) (y : ℕ → ℝ) : Initial :=
  let z := decoder t (mark t u y)
  (z.2 (),z.1 ())

@[fun_prop] theorem samples_meas (u : ℕ → ℝ) : Measurable (samples u) :=
  measurable_pi_lambda _ fun n => (measurable_pi_apply (u n)).fst

@[fun_prop] theorem mark_meas (t : ℝ) (u : ℕ → ℝ) : Measurable (mark t u) :=
  measurable_pi_lambda _ fun n => measurable_const.prodMk
    (measurable_pi_lambda _ fun _ => measurable_pi_apply n)

@[fun_prop] theorem readState_meas (t : ℝ) (u : ℕ → ℝ) : Measurable (readState t u) := by
  unfold readState
  fun_prop

variable {u : ℕ → ℝ} {t : ℝ}

theorem Accumulates.near (hu : Accumulates u) (t : ℝ) (y : ℕ → ℝ) :
    Near t (mark t u y) := by
  intro ε hε
  obtain ⟨n,hn,he⟩ := hu ε hε
  exact ⟨n,by simpa only [mark,max_eq_left hn.le,add_sub_cancel_left] using And.intro hn he⟩

theorem samples_phase {x : Initial} {w : ℝ → ℝ} {X : Missing.OU.Path}
    (h : Solution x w X) (hw : w 0 = 0) (ht : 0 ≤ t) (hu : Accumulates u) :
    readState t u (samples u (fun r => X (t+max r 0))) = (X t).swap := by
  have he := (free h hw).phase ht
    (hu.near t (samples u (fun r => X (t+max r 0)))) (fun _ _ => rfl)
  unfold readState
  rw [he]
  rfl

assert_kernel_only readState_meas
assert_kernel_only samples_phase
end TetraStereo.Engine.RingSaddle.Split.Stamp
