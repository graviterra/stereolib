import TetraStereo.Combinatorics.UniversalChoiceDual
import Mathlib.Data.Real.Sqrt

/-! # All finite sums of one-dimensional readings form a convex cone

A row of coefficients supports the cone exactly when it supports every
one-dimensional reading. No rank bound or compactness is assumed.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual
open Set
variable {X E : Type}

def traces [AddCommMonoid E] (sample : X → E) : Set E :=
  {p | ∃ l : List X, (l.map sample).sum = p}

section Add
variable [AddCommMonoid E] {g : X → E} {x y : E}

theorem traces_zero (g : X → E) : 0 ∈ traces g := ⟨[],rfl⟩

theorem traces_one (g : X → E) (x : X) : g x ∈ traces g := ⟨[x],by simp⟩

theorem traces_add (hx : x ∈ traces g) (hy : y ∈ traces g) : x + y ∈ traces g := by
  obtain ⟨l,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  exact ⟨l ++ k,by simp⟩
end Add

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convex_traces {g : X → E} (scale : ∀ r : ℝ, ∀ x, ∃ y, g y = (r^2) • g x) :
    Convex ℝ (traces g) := by
  have pos (t : ℝ) (ht : 0 ≤ t) (x : E) (hx : x ∈ traces g) : t • x ∈ traces g := by
    obtain ⟨l,rfl⟩ := hx
    induction l with
    | nil => simpa using traces_zero g
    | cons a as ih =>
      obtain ⟨y,hy⟩ := scale (Real.sqrt t) a
      rw [Real.sq_sqrt ht] at hy
      rw [List.map_cons,List.sum_cons,smul_add,← hy]
      exact traces_add (traces_one g _) ih
  exact fun x hx y hy a b ha hb _ => traces_add (pos a ha x hx) (pos b hb y hy)

def certifies (sample : X → E × ℝ) (a : E) (b K : ℝ) (w : E →ₗ[ℝ] ℝ) :=
  w a = b ∧ (∀ x, |w x| ≤ K * ‖x‖) ∧ ∀ x, (sample x).2 ≤ w (sample x).1

theorem tight_iff {g : X → E × ℝ} {a : E} {b K : ℝ} {w : E →ₗ[ℝ] ℝ} :
    tight (traces g) a b K w ↔ certifies g a b K w := by
  constructor
  · rintro ⟨ha,hn,h⟩
    exact ⟨ha,hn,fun x => h _ (traces_one _ x)⟩
  rintro ⟨ha,hn,h⟩
  refine ⟨ha,hn,?_⟩
  rintro _ ⟨l,rfl⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,Prod.fst_add,Prod.snd_add,map_add]
    exact add_le_add (h x) ih

theorem traces_iff {g : X → E × ℝ} (scale : ∀ r : ℝ, ∀ x, ∃ y, g y = (r^2) • g x)
    {a : E} {b K : ℝ} (ref : (a,b) ∈ traces g) (hk : 0 ≤ K) :
    (∀ p ∈ traces g, p.2 ≤ b + K * ‖p.1 - a‖) ↔ ∃ w, certifies g a b K w :=
  (support_iff (convex_traces scale) (traces_zero g) ref (traces_add ref ref) hk).trans
    (exists_congr fun _ => tight_iff)

assert_kernel_only traces_zero
assert_kernel_only traces_one
assert_kernel_only traces_add
assert_kernel_only convex_traces
assert_kernel_only tight_iff
assert_kernel_only traces_iff
end TetraStereo.Combinatorics.Universal.Choice.Dual
