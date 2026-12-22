import TetraStereo.Gaussian.PrimaryCentral
import TetraStereo.Gaussian.PrimaryPasted

/-!
# Graviterra — old event pasting in the diagonal chamber model

For any diagonal pair, any output budget and any partition, cut-stable
old relations satisfy the precise pasting hypotheses. This includes the
two-chamber projection with different primary support on each chamber.
The construction concerns the old event geometry. It does not assert the
existence of arbitrary divisible frames inside one-dimensional fibres.
-/

noncomputable section
namespace Graviterra.Primary.Chambers
open MeasureTheory Filter Packing Wire
variable {K I ι : Type*} [Field K] [DecidableEq I] [MeasurableSpace I]

theorem pasting (ι : Type*) (μ : Measure I) (h : ℕ) (u v : I → K) :
    Pasting ι h (diagonal u) (diagonal v) μ (fun i => val i) old := by
  constructor
  · intro L ok s z hz
    simp only [Submodule.mem_iInf] at hz ⊢
    exact fun i => ok i s z (hz i)
  intro w _
  refine ⟨events K h w,diagonal_commutes h w u,diagonal_commutes h w v,?_,?_,?_⟩
  · intro i L hl
    exact hl {b | w b = i}
  · intro i L hl
    exact pullback hl {b | w b = i}
  intro i L M hl hm eq
  apply Eventually.of_forall
  intro x hx
  let s := {b | w b = i}
  have hi : x ∈ s := hx
  change (run L (diagonal u)).map (cut K s) = (run M (diagonal u)).map (cut K s) at eq
  exact (localize hl hi u).symm.trans ((congrArg (val x) eq).trans (localize hm hi u))

theorem example_projection (ι : Type*) (μ : Measure Bool) (h : ℕ) (v : Bool → K) :
    Pasting ι h (diagonal (spectrum K)) (diagonal v) μ (fun i => val i) old ∧
      (∀ b, ¬ (localRank (spectrum K) b).Strict) ∧
      ∀ b, (localRank (spectrum K) b).law (roots (spectrum K))
        (distinct _ spectrum_injective) = Law.companion b 0 :=
  ⟨pasting ι μ h _ _,not_strict K,(projection K).2.2⟩

end Graviterra.Primary.Chambers

#print axioms Graviterra.Primary.Chambers.pasting
#print axioms Graviterra.Primary.Chambers.example_projection
