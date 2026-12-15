import TetraStereo.Combinatorics.UniversalMeterBasic

/-!
# Cost of symbolic pseudo-division

Cancellation reads both leading coefficients, counts the list lengths,
removes both final cells, scales and shifts the resulting polynomials
and performs a subtraction. All of these scans are charged, including
the repeated length checks made by the remainder loop. The resulting
quadratic bound also holds for an empty or formally zero divisor.
-/

namespace TetraStereo.Combinatorics.Universal.Work

open HexagonCage.Runtime
variable {α : Type}

def cancelM (n d : UP α) : Meter (UP α) :=
  ((leadM d).both (leadM n) (fun a b => (a*a,a*b))).next fun coeff =>
  ((lengthM n).both (lengthM d) (· - ·)).next fun k =>
  ((dropM n).next (scaleM coeff.1)).next fun left =>
  ((dropM d).next (scaleM coeff.2)).next fun scaled =>
  (shiftM k scaled).next fun right =>
  minusM left right

def remAuxM : ℕ → UP α → UP α → Meter (UP α)
  | 0, n, _ => unitOp n
  | k+1, n, d =>
    ((lengthM n).both (lengthM d) (fun i j => decide (i < j))).next fun stop =>
    if stop then unitOp n else (cancelM n d).next (fun p => remAuxM k p d)

def remM (n d : UP α) := (lengthM n).next (fun k => remAuxM k n d)

theorem cancelM_out (n d : UP α) : (cancelM n d).out = UP.cancel n d := by
  simp only [cancelM,Meter.next,Meter.both,leadM_out,lengthM_out,dropM_out,scaleM_out,
    shiftM_out,minusM_out,UP.cancel]

theorem cancelM_bound (n d : UP α) :
    (cancelM n d).steps ≤ 12*(n.length+d.length+2) := by
  let a := UP.lead d * UP.lead d
  let b := UP.lead d * UP.lead n
  let k := n.length - d.length
  have hs := minusM_bound (UP.scale a n.dropLast) (UP.shift k (UP.scale b d.dropLast))
  rw [UP.scale_length, UP.shift_length, UP.scale_length,List.length_dropLast,
    List.length_dropLast] at hs
  have hu := scaleM_bound a n.dropLast
  have hv := scaleM_bound b d.dropLast
  rw [List.length_dropLast] at hu hv
  have hw := shiftM_bound k (UP.scale b d.dropLast)
  have hn := leadM_bound n
  have hd := leadM_bound d
  have hn' := dropM_bound n
  have hd' := dropM_bound d
  simp only [cancelM,Meter.next,Meter.both,leadM_out,lengthM_out,lengthM_steps,dropM_out,
    scaleM_out,shiftM_out]
  dsimp only [a,b,k] at hs hu hv hw
  omega

theorem cancel_length_le (n d : UP α) (h : d.length ≤ n.length) :
    (UP.cancel n d).length ≤ n.length := by
  rw [UP.cancel,UP.minus_length,UP.scale_length,UP.shift_length,UP.scale_length,
    List.length_dropLast,List.length_dropLast]
  omega

theorem remAuxM_out (k : ℕ) (n d : UP α) :
    (remAuxM k n d).out = UP.remAux k n d := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [remAuxM,UP.remAux]
    simp only [Meter.next,Meter.both,lengthM_out,decide_eq_true_eq,cancelM_out]
    split
    · rfl
    · exact ih _

theorem rem_length_le (n d : UP α) : (UP.rem n d).length ≤ n.length := by
  suffices h : ∀ k (p : UP α), (UP.remAux k p d).length ≤ p.length from h _ _
  intro k p
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    rw [UP.remAux]
    split
    · exact le_rfl
    next h => exact (ih _).trans (cancel_length_le _ _ (not_lt.mp h))

theorem remAuxM_bound (k : ℕ) (n d : UP α) :
    (remAuxM k n d).steps ≤ 1 + k*(16*(n.length+d.length+2)) := by
  induction k generalizing n with
  | zero => simp [remAuxM,unitOp]
  | succ k ih =>
    rw [remAuxM,Nat.succ_mul]
    simp only [Meter.next,Meter.both,lengthM_steps,lengthM_out,decide_eq_true_eq,cancelM_out]
    split
    · simp only [unitOp]
      omega
    next h =>
      have hl := cancel_length_le n d (not_lt.mp h)
      have hu : (remAuxM k (UP.cancel n d) d).steps ≤
          1 + k*(16*(n.length+d.length+2)) := by
        apply le_trans (ih _)
        gcongr
      have hc := cancelM_bound n d
      dsimp only
      omega

theorem remM_out (n d : UP α) : (remM n d).out = UP.rem n d := by
  simp only [remM,Meter.next,lengthM_out,remAuxM_out,UP.rem]

theorem remM_bound (n d : UP α) :
    (remM n d).steps ≤ 24*(n.length+d.length+2)^2 := by
  simp only [remM,Meter.next,lengthM_steps,lengthM_out]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (remAuxM_bound n.length n d) _) _)
  nlinarith

assert_kernel_only cancelM_out
assert_kernel_only cancelM_bound
assert_kernel_only cancel_length_le
assert_kernel_only remAuxM_out
assert_kernel_only remAuxM_bound
assert_kernel_only rem_length_le
assert_kernel_only remM_out
assert_kernel_only remM_bound

end TetraStereo.Combinatorics.Universal.Work
