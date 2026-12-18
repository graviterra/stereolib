import TetraStereo.Combinatorics.UniversalMolClarParitySharp

/-! # Deterministic decision trees of exact scalar observations

A branch can depend on the entire preceding transcript. Trees
are well founded, with no uniform depth assumption. Repeated
queries are permitted. Agreement on the distinct coordinates
visited on a run is equivalent to reproducing that run.
-/
namespace TetraStereo.Clar.Parity
open Finset
open scoped Classical
noncomputable section

inductive Plan (Ω : Type*) where
  | halt
  | ask (i : Ω) (next : ℝ → Plan Ω)

namespace Plan
variable {Ω : Type*}

def record (q : Ω → ℝ) : Plan Ω → List (Ω × ℝ)
  | halt => []
  | ask i next => (i,q i) :: record q (next (q i))

def visited (q : Ω → ℝ) (T : Plan Ω) := ((record q T).map Prod.fst).toFinset

theorem visited_card (q : Ω → ℝ) (T : Plan Ω) : (visited q T).card ≤ (record q T).length := by
  unfold visited
  exact (List.toFinset_card_le _).trans (List.length_map ..).le

theorem record_iff (q f : Ω → ℝ) (T : Plan Ω) :
    record q T = record f T ↔ ∀ i ∈ visited q T, q i = f i := by
  induction T with
  | halt => simp [record,visited]
  | ask i next ih =>
    have step : visited q (.ask i next) = insert i (visited q (next (q i))) := by
      simp [visited,record]
    rw [step,forall_mem_insert]
    simp only [record,List.cons.injEq,Prod.mk.injEq,true_and]
    exact and_congr_right fun u => by rw [←u,ih]

def fixed : List Ω → Plan Ω
  | [] => halt
  | i :: rest => ask i fun _ => fixed rest

theorem fixed_length (q : Ω → ℝ) (s : List Ω) :
    (record q (fixed s)).length = s.length := by
  induction s <;> simp [fixed,record, *]

theorem fixed_visited (q : Ω → ℝ) (s : List Ω) :
    visited q (fixed s) = s.toFinset := by
  unfold visited
  induction s <;> simp [fixed,record, *]

assert_kernel_only record_iff
end Plan
end
end TetraStereo.Clar.Parity
