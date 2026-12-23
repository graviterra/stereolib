import TetraStereo.Engine.RingRotorSplitBiasNewLScan

/-! # First-exit coordinates of the integer partial sums -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

def jump (b : Bool) : ℤ := if b then 1 else -1

def position (w : Bits) : ℕ → ℤ
  | 0 => 0
  | n+1 => jump (w 0) + position (fun i => w (i+1)) n

theorem position_append (w : Bits) (t u : ℕ) :
    position w (t+u) = position w t + position (drop t w) u := by
  induction t generalizing w with
  | zero => simp [position,show drop 0 w = w by ext; simp [drop]]
  | succ t ih =>
    rw [Nat.succ_add,position,position,ih,add_assoc]
    have he : drop t (fun i => w (i+1)) = drop (t+1) w := by
      ext k
      simp [drop,add_assoc,add_comm 1]
    rw [he]

theorem position_step (w : Bits) (t : ℕ) :
    position w (t+1) = position w t + jump (w t) := by
  rw [position_append]
  simp [position,drop]

theorem local_position (w : Bits) (q : Bool) (t u : ℕ) :
    position (mirror q (drop t w)) u =
      if q then position w t - position w (t+u) else position w (t+u) - position w t := by
  induction u with
  | zero => simp [position]
  | succ u ih =>
    rw [position_step,ih,Nat.add_succ,position_step w]
    cases q <;> cases h : w (t+u) <;> simp [mirror,drop,adjust,jump,h] <;> omega

theorem hit_path {w : Bits} {b : Bool} (h : hit N n i (take n w) = some b) :
    ((i:ℤ) + position w n = if b then (N:ℤ) else 0) ∧
    ∀ u < n, 0 < (i:ℤ) + position w u ∧ (i:ℤ) + position w u < N := by
  induction n generalizing i w with
  | zero =>
    rw [hit] at h
    split at h
    · rename_i hi
      obtain rfl := Option.some.inj h
      simp [position]
      split <;> omega
    contradiction
  | succ n ih =>
    rw [hit] at h
    split at h
    · rename_i hi
      let j := if w 0 then i+1 else i-1
      let v : Bits := fun k => w (k+1)
      have hj : (j:ℤ) = (i:ℤ) + jump (w 0) := by
        cases h' : w 0 <;> simp [j,jump,h']
        omega
      obtain ⟨he,hp⟩ := ih (i := j) (w := v) h
      rw [hj] at he hp
      constructor
      · rw [position, ← add_assoc]
        exact he
      intro u hu
      cases u with
      | zero => rw [position]; omega
      | succ u =>
        rw [position,← add_assoc]
        exact hp u (by omega)
    contradiction

assert_kernel_only position_step
assert_kernel_only local_position
assert_kernel_only hit_path
end TetraStereo.Engine.RingSaddle.Lattice.Walk
