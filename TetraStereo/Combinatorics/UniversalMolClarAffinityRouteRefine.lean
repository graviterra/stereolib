import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteTerminal

/-! # Partitioning a partial transcript into all possible extensions -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {V Z : Type*} {A B : V → Bool}

def Extends (A B : V → Bool) := ∀ i, A i = true → B i = true

theorem project (e : Extends A B) (pad : Z) (z) :
    report pad A (report pad B z) = report pad A z := by
  funext i
  by_cases a : A i = true
  · simp only [report,a,e i a,if_true]
  simp [report,a]

theorem segment_refine [Fintype V] [DecidableEq V] [Fintype Z] {M : Type*} [AddCommMonoid M]
    (e : Extends A B) (pad : Z) (y) (f : (V → Z) → M) :
    (∑ z ∈ Batch.segment pad A y, f z) =
      ∑ w ∈ Batch.segment pad A y, ∑ z ∈ Batch.segment pad B w, f z := by
  have p (w) : (∑ z ∈ Batch.segment pad B w, f z) =
      ∑ z, if report pad B z = w then f z else 0 := by
    rw [Batch.segment,sum_filter]
  simp_rw [p]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_filter,mem_univ,true_and,Batch.segment,project e,sum_filter]

theorem root_segment [Fintype V] [DecidableEq V] [Fintype Z] (pad : Z) :
    Batch.segment pad (fun _ : V => false) (fun _ => pad) = univ := by
  ext z; simp [Batch.segment]
  funext i; simp [report]

theorem final_segment [Fintype V] [DecidableEq V] [Fintype Z] (pad : Z) (y : V → Z) :
    Batch.segment pad (fun _ : V => true) y = {y} := by
  have p (t : V → Z) : report pad (fun _ => true) t = t := by funext i; simp [report]
  ext z; simp [Batch.segment,p]

assert_kernel_only segment_refine

end
end TetraStereo.Clar.Affinity.Route
