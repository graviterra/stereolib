import TetraStereo.Combinatorics.UniversalMolClarSixDoubleComplete

/-! # A uniform neighborhood for all tangent replacements
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {n : ℕ} {S : Finset ℂ}

def Nearby (n : ℕ) (S : Finset ℂ) (d : ℝ) :=
  ∀ x y : ℂ, ‖x‖ < d → ‖y‖ < d → ∀ T ⊆ S, ∀ l h : Bool,
    S.card ≤ T.card+l.toNat+h.toNat → Safe n l h T x y

theorem Level.radius (w : Level n true S) : ∃ d, 0 < d ∧ Nearby n S d := by
  let A := {p : ℂ × ℂ | ∀ T : S.powerset, ∀ l h : Bool,
    S.card ≤ T.val.card+l.toNat+h.toNat → Safe n l h T.val p.1 p.2}
  have o : IsOpen A := by
    unfold A
    rw [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun T => ?_
    rw [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun l => ?_
    rw [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun h => open_if _ _ fun _ => ?_
    simpa using safe_open n l h (univ : Finset T.val)
      (W := fun _ : ℂ × ℂ => fun i : T.val => i.val)
      continuous_const continuous_fst continuous_snd
  have e : ((0,0) : ℂ × ℂ) ∈ A :=
    fun T l h b => safe_iff.mpr (w.rule (mem_powerset.mp T.property) b)
  obtain ⟨d,u,v⟩ := Metric.isOpen_iff.mp o _ e
  refine ⟨d,u,fun x y a b T t l h g => ?_⟩
  have p : (x,y) ∈ A := v (by simp [Metric.mem_ball,Prod.dist_eq,a,b])
  exact p ⟨T,mem_powerset.mpr t⟩ l h g

assert_kernel_only Level.radius
end
end TetraStereo.Clar.Six.Double
