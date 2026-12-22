import TetraStereo.Gaussian.ScalarColumnRelation

/-!
# Graviterra — the exact excess is an agreement rank in an old quotient

Subtracting the generic kernel rank leaves the rank of the agreement
inputs outside the zero class. The quotient depends on the old equation
alone. Its domain rank is bounded by the original projected input rank.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {I J : Type} [Fintype I] [Fintype J] {P : Set (I → Space S)} {Z : Set (J → Space S)}
  (i o : J → I)

theorem rank_saturated (hp : (ambient S).alg.has P) (hz : (ambient S).alg.has Z) :
    rank (plus (select i '' P) Z) - rank Z = rank P - rank (restrictInput P i Z) := by
  have m : rank (plus (select i '' P) Z) + rank (select i '' P ∩ Z) =
      rank (select i '' P) + rank Z :=
    modular (ranks S) (image_has (select_has (ambient S).alg i) hp) hz
  linarith only [m,ScalarLocal.restricted_rank i hp hz]

theorem domain_budget (hp : (ambient S).alg.has P) (hz : (ambient S).alg.has Z) :
    rank (start (saturation i o P Z)) - rank Z ≤ rank (select i '' P) := by
  rw [saturated_start i o hz]
  have h := image_has (select_has (ambient S).alg i) hp
  have le : 0 ≤ rank (select i '' P ∩ Z) := nonneg (ranks S) ((ambient S).alg.cap h hz)
  have m : rank (plus (select i '' P) Z) + rank (select i '' P ∩ Z) =
      rank (select i '' P) + rank Z := modular (ranks S) h hz
  linarith only [le,m]

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient S) D) (hu : Admissible D U)
include hd l cl hu

theorem quotient_formula (hp : D.has P) :
    ∃ Z : Set (J → Space S), D.has Z ∧ D.has (saturation i o P Z) ∧
      VerticalIn (saturation i o P Z) Z ∧
      ∀ X : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph X) → Preserves D X →
        Z ⊆ agreement (saturation i o P Z) X ∧
        rank (part (residual i o X) P) - rank (part (residual i o U) P) =
          rank (agreement (saturation i o P Z) X) - rank Z := by
  obtain ⟨Z,hz,det,onto⟩ := canonical i o hd cl hp
  refine ⟨_,hz,saturation_old i o l hp hz,saturated_vertical i o (hd hz) det,?_⟩
  intro X hx keep
  rw [saturated_agreement i o (hd hp) (hd hz) (keep hz) (onto X hx keep)]
  have kx := part_has (graph_residual i o hx) (hd hp)
  refine ⟨fun z h => ⟨0,⟨0,(ambient S).zero kx,(select i).map_zero⟩,z,h,zero_add _⟩,?_⟩
  rw [rank_saturated i kx (hd hz)]
  have E : part (residual i o U) (restrictInput P i Z) = part (residual i o U) P := by
    ext v
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hu.avoids hp hz i o det v h.1 ?_⟩,h.2⟩⟩
    exact funext ((res_zero _ _ _ _).mp h.2)
  have F : part (residual i o X) (restrictInput P i Z) =
      restrictInput (part (residual i o X) P) i Z := by
    ext v
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  have hw := hd (restrict_has i hp hz)
  have x := nullity (ranks S) (graph_residual i o hx) hw
  have u := nullity (ranks S) (graph_residual i o hu.graph) hw
  rw [F,onto X hx keep] at x
  rw [E,onto U hu.graph hu.keep] at u
  exact congrArg (_ - ·) (add_left_cancel (u.symm.trans x))

#print axioms rank_saturated
#print axioms domain_budget
#print axioms quotient_formula

end Graviterra.ScalarIteration
end
