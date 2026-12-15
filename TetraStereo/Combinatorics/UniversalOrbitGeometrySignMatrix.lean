import TetraStereo.Combinatorics.UniversalGaugeMeter

/-!
# Signed components use the hydrogen-exchange matrix solver

Each ordered pair has two independent flags. The first forces equal
bits. The second forces opposite bits. Both can hold, even on the
diagonal. Encode violations as unit costs and ask the existing
materialized weighted solver for threshold zero. The flags are read
once per ordered pair, before the four costs of a row are evaluated.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
open UniversalStereo.Gauge
variable {n : ℕ}

abbrev Flags := Bool × Bool
abbrev Edges (n : ℕ) := Fin n → Fin n → Flags

def permitted (p : Flags) (a b : Bool) : Prop :=
  (p.1 = true → a = b) ∧ (p.2 = true → a ≠ b)

def good (E : Edges n) (d : Fin n → Bool) := ∀ i j, permitted (E i j) (d i) (d j)

def charge (p : Flags) (a b : Bool) : ℕ := (if a = b then p.2 else p.1).toNat

def ops : Ops ℕ := ⟨0,fun a b => decide (a ≤ b)⟩

theorem ops_ok : Interprets ops (fun a : ℕ => (a : ℝ)) where
  zero := Nat.cast_zero
  le a b := by simp [ops]

def schedule (n : ℕ) := (List.finRange n).product (List.finRange n)

def row (i j : Fin n) (p : Flags) : Reading (Fin n) ℕ := ⟨i,j,charge p⟩

def rows (E : Edges n) := (schedule n).map fun k => row k.1 k.2 (E k.1 k.2)

theorem rows_length (E : Edges n) : (rows E).length = n^2 := by
  rw [rows,List.length_map]
  exact (List.length_product (List.finRange n) (List.finRange n)).trans
    (by rw [List.length_finRange,sq])

theorem charge_iff (p : Flags) (a b : Bool) :
    (charge p a b : ℝ) ≤ 0 ↔ permitted p a b := by
  rcases p with ⟨_|_,_|_⟩ <;> cases a <;> cases b <;> norm_num [charge,permitted]

theorem fits_iff (E : Edges n) (d : Fin n → Bool) :
    Fits (fun a : ℕ => (a : ℝ)) (rows E) 0 d ↔ good E d := by
  constructor
  · intro h i j
    exact (charge_iff _ _ _).mp (h (row i j (E i j))
      (List.mem_map.mpr ⟨(i,j),List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩))
  intro h r hr
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hr
  exact (charge_iff _ _ _).mpr (h i j)

def assign (E : Edges n) :=
  let answer := UniversalStereo.Gauge.solve ops (rows E)
  if answer.1 = 0 then some answer.2 else none

theorem assign_iff (E : Edges n) :
    (assign E).isSome = true ↔ ∃ d, good E d := by
  have h := UniversalStereo.Gauge.solve_iff ops_ok (rows E) 0
  simp only [le_refl,true_and,fits_iff] at h
  rw [← h]
  simp [assign]

theorem assign_some {E : Edges n} {v : Vector Bool n} (e : assign E = some v) :
    good E (bits v) := by
  simp only [assign] at e
  split at e
  · rename_i h
    cases e
    have ok := (solve_fits ops_ok (rows E)).2
    rw [h,Nat.cast_zero,fits_iff] at ok
    exact ok
  contradiction

theorem comparisons (E : Edges n) :
    (solveMeter ops (rows E)).2 ≤ 16*n^3 + 12*n^2 + 4*n := by
  apply (solveMeter_bound _ _).trans
  rw [rows_length]
  exact le_of_eq (by ring)

assert_kernel_only ops_ok
assert_kernel_only rows_length
assert_kernel_only charge_iff
assert_kernel_only fits_iff
assert_kernel_only assign_iff
assert_kernel_only assign_some
assert_kernel_only comparisons

/-- Three reversing edges are inconsistent. Two reversing edges and
one preserving edge admit two complementary assignments. -/
private def triangle (odd : Bool) : Edges 3 := fun i j =>
  if j.val = (i.val+1)%3 then
    if i = 2 then (!odd,odd) else (false,true)
  else (false,false)

#guard (assign (triangle true)).isNone
#guard (assign (triangle false)).isSome
#guard (assign (n := 1) (fun _ _ => (true,true))).isNone
#guard (assign (n := 0) (fun _ _ => (true,true))).isSome

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
