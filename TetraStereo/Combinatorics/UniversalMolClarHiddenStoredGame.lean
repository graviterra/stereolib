import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredLower

/-! # An abstract binary experiment with consistent local prefix probabilities -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

/-- Two hypotheses on one copy. A local action prescribes a measurement
on each site, with arbitrary placeholders on sites not queried yet.
The affinity floor is required for *single-copy* policies only. -/
structure Game (V Z R : Type*) [Fintype V] [DecidableEq V] [Fintype Z] where
  ok : (V → Z → R) → Prop
  P : Bool → (V → Z → R) → (V → Z) → ℝ
  probability : ∀ b F, ok F → Distribution (P b F)
  stable : ∀ b, Stable ok (P b)
  δ : ℝ
  lo : 0 ≤ δ
  hi : δ ≤ 1
  floor : ∀ k H, Route.Policy k ok H →
    1-δ ≤ Hidden.affinity (fun z => P false (H z) z) (fun z => P true (H z) z)

variable {V Z R : Type*} [Fintype V] [DecidableEq V] [Fintype Z] (g : Game V Z R)
  {A B : V → Bool} {F G : V → Z → R} {y : V → Z} {pad : Z} {k : ℕ}

def Game.mass (b : Bool) (pad : Z) (A : V → Bool) (F : V → Z → R) (y : V → Z) :=
  ∑ z ∈ Batch.segment pad A y, g.P b F z

theorem Game.mass_ge (b : Bool) (pad : Z) (A : V → Bool) (y : V → Z) (h : g.ok F) :
    0 ≤ g.mass b pad A F y := sum_nonneg fun _ _ => (g.probability b F h).1 _

theorem Game.step (b : Bool) (pad : Z) (y : V → Z) (f : g.ok F) (u : Extends A B)
    (a : g.ok G) (e : ∀ i, A i = true → G i = F i) :
    (∑ z ∈ Batch.segment pad A y, g.mass b pad B G z) = g.mass b pad A F y := by
  unfold mass
  rw [←segment_refine u]
  exact g.stable b pad A y F G f a e

theorem Game.empty_mass (b : Bool) (pad : Z) (y : V → Z) (f : g.ok F) :
    g.mass b pad (fun _ => false) F y = if y = (fun _ => pad) then 1 else 0 := by
  by_cases e : y = (fun _ => pad)
  · rw [e,if_pos rfl,mass,root_segment]
    exact (g.probability b F f).2
  have d : Batch.segment pad (fun _ => false) y = ∅ := by
    ext z
    have r : report pad (fun _ => false) z = fun _ => pad := by funext i; simp [report]
    simp [Batch.segment,r,Ne.symm e]
  rw [mass,d,sum_empty,if_neg e]

assert_kernel_only Game.step
assert_kernel_only Game.empty_mass

end Stored

end
end TetraStereo.Clar.Hidden
