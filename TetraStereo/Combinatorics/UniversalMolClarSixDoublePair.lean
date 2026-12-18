import TetraStereo.Combinatorics.UniversalMolClarSixDoubleSingle

/-! # Two replacement probes and the final degree drop
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {n : ℕ} {S T : Finset ℂ} {d : ℝ} {x y : ℂ} {a : Bool}

theorem Fresh.drop (w : Fresh (insert x S) y) : Fresh S y := w.on (subset_insert _ _)

theorem Supply.pair (w : Supply n S d) (v : Fresh S x) (p : Fresh (insert x S) y)
    (j : ‖x‖ < d) (k : ‖y⁻¹‖ < d) (u : T ⊆ S) (e : S.card = T.card+2)
    (b : a = true → 2*n ≤ S.card+2) :
    Flexible (if a then n else n-1) (insert y (insert x T)) := by
  have g := p.on (insert_subset_insert _ u)
  have m : (insert y (insert x T)).card = S.card := by rw [g.size,(v.on u).size,e]
  have h := w.size
  cases a
  · exact g.gen.full (by simp;omega)
  have r := b rfl
  rcases le_or_gt (2*n) (S.card+1) with c|c
  · exact g.gen.full (by simp;omega)
  apply g.gen.flexible (by simp;omega)
  rw [insert_comm]
  exact (w.near c x y⁻¹ j k T u true true e.le).both v.above p.above

assert_kernel_only Supply.pair
end
end TetraStereo.Clar.Six.Double
