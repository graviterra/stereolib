import TetraStereo.KernelOnly
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An irrational exception inside shrinking rational boxes

The parameter t is the reciprocal of a natural number. Clearing the
denominator in the quadratic leaves a square strictly between two
successive integer squares. The whole length interval approaches 1,
so every local condition at (1,0) holds uniformly for large indices.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open Set Filter
open scoped Topology

noncomputable def tilt (n : ℕ) : ℝ := 1 / (n:ℝ)
noncomputable def interval (n : ℕ) := Icc (1-6*tilt n/5) (1-4*tilt n/5)
noncomputable def exception (n : ℕ) := (Real.sqrt ((n:ℝ)^2+1)-1)/n

variable {n : ℕ}

theorem tilt_bounds (hn : 20 ≤ n) : 0 < tilt n ∧ tilt n ≤ 1/20 := by
  have h : (20:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  exact ⟨one_div_pos.mpr p,one_div_le_one_div_of_le (by norm_num) h⟩

theorem interval_bounds (hn : 20 ≤ n) {r : ℝ} (hr : r ∈ interval n) :
    0 < r ∧ r < 1 := by
  obtain ⟨l,u⟩ := hr
  obtain ⟨a,b⟩ := tilt_bounds hn
  constructor <;> linarith

theorem interior (hn : 20 ≤ n) :
    exception n ∈ Ioo (1-6*tilt n/5) (1-4*tilt n/5) := by
  have h : (20:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have lo : (n:ℝ) < Real.sqrt ((n:ℝ)^2+1) :=
    (Real.lt_sqrt p.le).mpr (by linarith)
  have hi : Real.sqrt ((n:ℝ)^2+1) < n+1/5 :=
    (Real.sqrt_lt (by positivity) (by positivity)).mpr (by linarith)
  unfold exception tilt
  constructor <;> field_simp <;> linarith

theorem exception_iff (hn : 20 ≤ n) {r : ℝ} (hr : r ∈ interval n) :
    r^2+2*tilt n*r = 1 ↔ r = exception n := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have a := (interval_bounds hn hr).1
  have eq : r^2 + 2*tilt n*r = 1 ↔ (r*n + 1)^2 = (n:ℝ)^2+1 := by
    unfold tilt
    field_simp
    constructor
    · intro e
      linarith only [congrArg (fun z : ℝ => z*n) e]
    intro e
    apply mul_right_cancel₀ p.ne'
    linarith only [e]
  rw [eq,sq (r*n+1),← Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity),exception,eq_div_iff p.ne']
  constructor <;> intro e <;> linarith

theorem irrational (hn : 20 ≤ n) : Irrational (exception n) := by
  have h : ¬ IsSquare (n^2+1) := by
    rintro ⟨m,e⟩
    rcases le_or_gt m n with l|l
    · nlinarith [Nat.mul_le_mul l l]
    have r : n+1 ≤ m := l
    nlinarith [Nat.mul_le_mul r r]
  have ir : Irrational (Real.sqrt ((n:ℝ)^2+1)) := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using irrational_sqrt_natCast_iff.mpr h
  rw [exception,irrational_div_natCast_iff]
  exact ⟨by omega,by simpa only [Nat.cast_one] using ir.sub_natCast 1⟩

theorem tilt_zero : Tendsto tilt atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1

theorem boundary (c : ℝ) : Tendsto (fun n => 1-c*tilt n/5) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((tilt_zero.const_mul c).div_const 5)

theorem converges : Tendsto exception atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (boundary 6) (boundary 4)
    ((eventually_ge_atTop 20).mono fun _ h => (interior h).1.le)
    ((eventually_ge_atTop 20).mono fun _ h => (interior h).2.le)

theorem uniform {G : ℝ × ℝ → Prop} (good : ∀ᶠ z in 𝓝 ((1,0):ℝ × ℝ), G z) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ interval n, G (r,tilt n) := by
  obtain ⟨U,a,V,b,sub⟩ := mem_nhds_prod_iff.mp good
  obtain ⟨l,u,⟨lo,hi⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp a
  filter_upwards [(boundary 6).eventually (lt_mem_nhds lo),
    (boundary 4).eventually (gt_mem_nhds hi),tilt_zero.eventually b] with n x y z r hr
  exact sub (show (r,tilt n) ∈ U ×ˢ V from
    ⟨inc ⟨lt_of_lt_of_le x hr.1,lt_of_le_of_lt hr.2 y⟩,z⟩)

assert_kernel_only tilt_bounds
assert_kernel_only interval_bounds
assert_kernel_only interior
assert_kernel_only exception_iff
assert_kernel_only irrational
assert_kernel_only tilt_zero
assert_kernel_only boundary
assert_kernel_only converges
assert_kernel_only uniform
end TetraStereo.Combinatorics.Universal.Guard.Bridge
