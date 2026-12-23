import TetraStereo.Engine.RingRotorSplitBiasNewLIID

/-! # First passage as a disjoint union of finite cylinders -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

/-- Coordinates are measured inward from the new outer boundary beside the current
endpoint. True increments move right and a true terminal mark means an exit at N. -/
def hit (N : ℕ) : (n : ℕ) → ℕ → (Fin n → Bool) → Option Bool
  | 0,i,_ => if i = 0 ∨ i = N then some (decide (i = N)) else none
  | n+1,i,v => if 0 < i ∧ i < N then
      hit N n (if v 0 then i+1 else i-1) (fun j => v j.succ) else none

theorem reads (N i n : ℕ) (v : Fin n → Bool) :
    (if hit N n i v = some true then (1:ℝ) else 0) = read N (rightExit N) n i v ∧
    (if hit N n i v = some false then (1:ℝ) else 0) =
      read N anyExit n i v - read N (rightExit N) n i v := by
  induction n generalizing i with
  | zero =>
    by_cases h : i = N <;> by_cases h' : i = 0 <;>
      simp [hit,read,anyExit,rightExit,h,h']
    split <;> simp
  | succ n ih =>
    rw [hit,read,read]
    split
    · exact ih _ _
    simp

theorem hit_unique {n m : ℕ} {b c : Bool} {w : Bits}
    (h : hit N n i (take n w) = some b) (k : hit N m i (take m w) = some c) :
    b = c ∧ n = m := by
  induction n generalizing m i w with
  | zero =>
    cases m with
    | zero => exact ⟨Option.some.inj (h.symm.trans k), rfl⟩
    | succ m =>
      rw [hit] at h
      rw [hit] at k
      split at h <;> split at k <;> first | omega | contradiction
  | succ n ih =>
    cases m with
    | zero =>
      rw [hit] at h
      rw [hit] at k
      split at h <;> split at k <;> first | omega | contradiction
    | succ m =>
      rw [hit] at h
      rw [hit] at k
      split at h
      · rename_i hi
        rw [if_pos hi] at k
        obtain ⟨he,hn⟩ := ih (i := if w 0 then i+1 else i-1) (m := m)
          (w := fun u => w (u+1)) h k
        exact ⟨he,congrArg Nat.succ hn⟩
      contradiction

def accepts (j : ℕ) (k : Outcome) : Set (Fin k.2 → Bool) :=
  {v | hit (j+2) k.2 1 v = some k.1}

def passage (j : ℕ) (k : Outcome) : Set Bits := take k.2 ⁻¹' accepts j k

theorem passage_meas (j : ℕ) (k : Outcome) : MeasurableSet (passage j k) :=
  take_meas k.2 (Set.to_countable _).measurableSet

theorem passage_unique {j : ℕ} {k l : Outcome} {w : Bits}
    (hk : w ∈ passage j k) (hl : w ∈ passage j l) : k = l :=
  Prod.ext (hit_unique (N := j+2) (i := 1) (w := w) (n := k.2) (m := l.2)
    (b := k.1) (c := l.1) hk hl).1 (hit_unique (N := j+2) (i := 1) (w := w)
      (n := k.2) (m := l.2) (b := k.1) (c := l.1) hk hl).2

assert_kernel_only reads
assert_kernel_only hit_unique
assert_kernel_only passage_unique
end TetraStereo.Engine.RingSaddle.Lattice.Walk
