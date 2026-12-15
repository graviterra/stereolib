import TetraStereo.Combinatorics.UniversalGaugeBottleneck
import TetraStereo.Combinatorics.UniversalGaugeLogicDecode

/-! # Exact minimum disagreement under arbitrary binary placements

One max-min closure suffices. A closed tolerance ε deletes all arcs of
strength at most ε. Consequently the critical error itself is feasible.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge
open Relation
variable {I A W : Type}

def peak (o : Ops W) (f : A → W) : List A → W
  | [] => o.zero
  | i :: is => o.hi (f i) (peak o f is)

variable {o : Ops W} {val : W → ℝ} {D : Grid (Lit I) W} {ε : ℝ} {ls : List (Lit I)}

theorem peak_le (h : Interprets o val) (f : A → W) (xs : List A) :
    val (peak o f xs) ≤ ε ↔ 0 ≤ ε ∧ ∀ i ∈ xs, val (f i) ≤ ε := by
  induction xs with
  | nil => simp [peak,h.zero]
  | cons i is ih =>
    simp only [peak,h.hi,max_le_iff,ih,List.forall_mem_cons]
    tauto

def conflict (o : Ops W) (Z : Grid (Lit I) W) (u : Lit I) :=
  o.lo (Z u (opp u)) (Z (opp u) u)

def critical (o : Ops W) (Z : Grid (Lit I) W) (ls : List (Lit I)) :=
  peak o (conflict o Z) ls

theorem diff (u : Lit I) : u ≠ opp u := by
  rcases u with ⟨a,_|_⟩ <;> simp [opp]

theorem critical_iff (h : Interprets o val) (cover : ∀ u, u ∈ ls) :
    val (critical o (close o D ls) ls) ≤ ε ↔ 0 ≤ ε ∧ Clear (Arc val ε D) := by
  rw [critical,peak_le h]
  have point (u : Lit I) : val (conflict o (close o D ls) u) ≤ ε ↔
      ¬ (ReflTransGen (Arc val ε D) u (opp u) ∧ ReflTransGen (Arc val ε D) (opp u) u) := by
    rw [← close_iff h cover,← close_iff h cover,conflict,h.lo,← not_lt,lt_min_iff]
    simp only [Arc,diff u,(diff u).symm,false_or]
  simp only [point,Clear]
  exact and_congr_right' ⟨fun h u => h u (cover u),fun h u _ => h u⟩

def reachable [DecidableEq A] (o : Ops W) (Z : Grid A W) (t : W) (i j : A) :=
  decide (i = j) || !(o.le (Z i j) t)

theorem reachable_exact [DecidableEq I] (h : Interprets o val) (cover : ∀ u, u ∈ ls)
    (t : W) : Exact (Arc val (val t) D) (reachable o (close o D ls) t) := by
  intro u v
  rw [← close_iff h cover]
  simp [reachable,Arc,← Bool.not_eq_true,h.le]

def best [DecidableEq I] (o : Ops W) (Z : Grid (Lit I) W) (ls : List (Lit I)) :=
  let t := critical o Z ls
  (t,decode (reachable o Z t) ls)

theorem best_sound [DecidableEq I] (h : Interprets o val) (cover : ∀ u, u ∈ ls)
    (dual : ∀ ε, Dual (Arc val ε D)) :
    let b := best o (close o D ls) ls
    0 ≤ val b.1 ∧ Models (Arc val (val b.1) D) b.2 := by
  have ok := (critical_iff (D := D) h cover).mp le_rfl
  exact ⟨ok.1,decode_models (dual _) (reachable_exact h cover _) cover ok.2⟩

theorem best_le [DecidableEq I] (h : Interprets o val) (cover : ∀ u, u ∈ ls)
    (dual : Dual (Arc val ε D)) :
    val (best o (close o D ls) ls).1 ≤ ε ↔
      0 ≤ ε ∧ ∃ x, Models (Arc val ε D) x := by
  rw [models_iff dual]
  exact critical_iff h cover

assert_kernel_only critical_iff
assert_kernel_only reachable_exact
assert_kernel_only best_sound
assert_kernel_only best_le

end TetraStereo.Combinatorics.UniversalStereo.Gauge
