import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackMass

/-! # Local comparison channels and the spectator identity -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch Feedback
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {r : Bool}
  {y : Sites I → Z} {L : (Sites I → Z) → Sites I → Z → Bra}

/-- An arbitrary complete family of single-spin frames with a pointwise
gap on each tile. No assumption on the layout of allowed rows across tiles. -/
def Layout.Gapped (r : Bool) (F : Sites I → Z → Bra) :=
  (∀ i, Frame (F i)) ∧ ∀ i,
    Separated r (law ((l.groups F).1 i) false) (law ((l.groups F).1 i) true)

def Layout.experiment (r : Bool) (pad : Z) (A : Sites I → Bool) (F : Sites I → Z → Bra)
    (y : Sites I → Z) (b : Bool) (c : Fin n → Bool) :=
  (∏ i, partialCut r pad ((l.groups A).1 i) ((l.groups F).1 i) ((l.groups y).1 i) b (c i)) *
    ∏ j, rear pad ((l.groups A).2 j) ((l.groups F).2 j) ((l.groups y).2 j)

omit [Fintype I] [Fintype J] in
theorem Layout.cut_step (r : Bool) (pad : Z) (y : Sites I → Z) (i)
    (f : ∀ i, Frame (F i)) (g : ∀ i, Frame (G i))
    (u : Extends A B) (e : ∀ i, A i = true → G i = F i) :
    ∃ T : (Site → Z) → Bool → Bool → ℝ, (∀ z d, Distribution (T z d)) ∧
      ∀ b c, partialCut r pad ((l.groups A).1 i) ((l.groups F).1 i) ((l.groups y).1 i) b c =
        ∑ z ∈ Batch.segment pad ((l.groups A).1 i) ((l.groups y).1 i),
          ∑ d, partialCut r pad ((l.groups B).1 i) ((l.groups G).1 i) z b d * T z d c :=
  partialCut_step r pad _ (l.head_frame f i) (l.head_frame g i)
    (fun t => u (l.sites (.inl (i,t)))) (fun t => e (l.sites (.inl (i,t))))

omit [Fintype I] [Fintype J] in
theorem Layout.dimer_step (pad : Z) (y : Sites I → Z) (j)
    (f : ∀ i, Frame (F i)) (g : ∀ i, Frame (G i))
    (u : Extends A B) (e : ∀ i, A i = true → G i = F i) :
    (∑ t ∈ Batch.segment pad ((l.groups A).2 j) ((l.groups y).2 j),
      rear pad ((l.groups B).2 j) ((l.groups G).2 j) t) =
      rear pad ((l.groups A).2 j) ((l.groups F).2 j) ((l.groups y).2 j) :=
  Hidden.rear_step pad _ (l.tail_frame f j) (l.tail_frame g j)
    (fun t => u (l.sites (.inr (j,t)))) (fun t => e (l.sites (.inr (j,t))))

assert_kernel_only Layout.cut_step
assert_kernel_only Layout.dimer_step

end
end TetraStereo.Clar.Hidden
