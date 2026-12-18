import TetraStereo.Combinatorics.UniversalMolClarSixDoubleSupply

/-! # One real loss can be exchanged for a small or large fresh probe
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {n : ℕ} {S T : Finset ℂ} {d : ℝ} {x : ℂ}

structure Fresh (S : Finset ℂ) (x : ℂ) : Prop where
  above : 0 < x.im
  new : x ∉ S
  gen : Generic (insert x S)

theorem Fresh.on (v : Fresh S x) (u : T ⊆ S) : Fresh T x :=
  ⟨v.above,fun h => v.new (u h),v.gen.restrict (insert_subset_insert _ u)⟩

theorem Fresh.size (v : Fresh S x) : (insert x S).card = S.card+1 :=
  card_insert_of_notMem v.new

theorem Supply.single (w : Supply n S d) (v : Fresh S x)
    (b : ‖x‖ < d ∨ ‖x⁻¹‖ < d) (u : T ⊆ S) (e : S.card = T.card+1) :
    Flexible n (insert x T) := by
  have g := (v.on u).gen
  have m := (v.on u).size
  rcases le_or_gt (2*n) (S.card+1) with p|p
  · exact g.full (by omega)
  have a := w.near p
  have l := w.size
  refine short_flexible g (by omega) ?_ ?_
  · rcases b with y|y
    · exact ordinary.mp ((a x 0 y w.zero T u true false e.le).left v.above)
    exact ordinary.mp ((a 0 x⁻¹ w.zero y T u false true e.le).right v.above)
  intro U t h
  by_cases j : x ∈ U
  · have q : U.erase x ⊆ S := by
      intro z k
      exact u ((mem_insert.mp (t (mem_erase.mp k).2)).resolve_left (mem_erase.mp k).1)
    have r : S.card ≤ (U.erase x).card+1+1 := by rw [card_erase_of_mem j];omega
    rw [←insert_erase j]
    rcases b with y|y
    · exact ((a x 0 y w.zero _ q true true r).left v.above).right_lower
    exact ((a 0 x⁻¹ w.zero y _ q true true r).right v.above).left_lower
  have i : U ⊆ T := by
    intro z k
    exact (mem_insert.mp (t k)).resolve_left fun h => j (h ▸ k)
  rw [eq_of_subset_of_card_le i (by omega)]
  exact w.lower u e

assert_kernel_only Supply.single
end
end TetraStereo.Clar.Six.Double
