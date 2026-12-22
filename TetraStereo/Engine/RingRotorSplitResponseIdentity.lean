import TetraStereo.Engine.RingRotorSplitResponseProcess
import TetraStereo.Engine.RingRotorSplitProfileNewBlockPartition

/-!
# The profile and the random-clock limit use the same marginal

Here the displacement variance is constant along each record.
The separate symmetric calibration in the stopping problem is unnecessary.
-/
set_option autoImplicit false
noncomputable section
open Real Set
namespace TetraStereo.Engine.RingSaddle.SplitExit
open Profile Profile.Block Inverse

variable {a : ℝ} {N : Option ℕ}

/-- Exact identity at all noise levels, before any limiting operations. -/
theorem profile_record (ha : 0 < a) (x : ℕ → ℝ) (N : Option ℕ) (s : ℝ) :
    tail ha (walk x) 0 N (exp (-2*s)) = record a s x N := by
  have he (m i : ℕ) : window (clock ha (walk x)) i m (exp (-(2*s))) =
      Bridge.info a (exp (-(2*s))) ((List.range m).map fun j => exp (x (i+j))) := by
    induction m generalizing i with
    | zero => simp [window,Bridge.info]
    | succ m ih =>
      rw [List.range_succ_eq_map,List.map_cons,List.map_map,window,Inverse.add,ih,Bridge.info]
      simp [clock,walk_step,Function.comp_def,add_comm,add_left_comm]
  have h (m : ℕ) : window (clock ha (walk x)) 0 m (exp (-2*s)) = finiteJ a s x m := by
    simpa only [neg_mul,finiteJ,word,List.map_map,Function.comp_def,zero_add] using he m 0
  cases N with
  | none => exact iSup_congr h
  | some n => simpa only [tail,Nat.sub_zero,record] using h n

theorem profile_marginal (ha : 0 < a) (x : ℕ → ℝ) (N : Option ℕ) :
    (fun s => marginal a s x N) = Profile.slope (tail ha (walk x) 0 N) := by
  have h : energy (tail ha (walk x) 0 N) = fun z => log (record a z x N) / 2 := by
    funext z
    rw [energy,profile_record]
  rw [Profile.slope,h]
  rfl

theorem molecular_speed (ha : 0 < a) (x : ℕ → ℝ) (hn : Response.Clock.Covers 1 N) (s : ℝ) :
    |deriv (fun t => marginal a t x N) s| ≤ 2 * marginal a s x N * (1-marginal a s x N) := by
  have h : covers 1 N := by rintro m rfl; exact hn
  have he := (regular ha (walk x) h).2.speed s
  rw [← profile_marginal ha] at he
  exact abs_le.mpr ⟨by linarith [he.1],he.2⟩

theorem molecular_roots (ha : 0 < a) (hd : a ≠ 1) (x : ℕ → ℝ)
    (hn : Response.Clock.Covers 1 N) {A : Set ℝ} (hA : IsCompact A) :
    {s ∈ A | marginal a s x N = 1/2}.Finite := by
  suffices {s ∈ A | Profile.slope (tail ha (walk x) 0 N) s = 1/2}.Finite by
    rwa [← profile_marginal ha] at this
  cases N with
  | none => exact infinite_roots _ hd hA
  | some m =>
    cases m with
    | zero => exact False.elim ((by decide : ¬ 1 ≤ (0:ℕ)) hn)
    | succ m =>
      rw [tail,Nat.sub_zero,← segment_record,Inverse.segment]
      exact record_roots _ _ hA

assert_kernel_only profile_record
assert_kernel_only profile_marginal
assert_kernel_only molecular_speed
assert_kernel_only molecular_roots
end TetraStereo.Engine.RingSaddle.SplitExit
