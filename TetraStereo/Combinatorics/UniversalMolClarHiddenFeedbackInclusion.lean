import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackCost

/-! # Embedding the static Pauli tests with exactly the same probabilities -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {r : Bool}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

omit [Fintype I] in
theorem fixed_pauli {F : Sites I → Bool → Bra} (h : PauliRows r F) :
    Route.Policy 1 (PauliRows r) (fun _ => F) :=
  ⟨false,F,h,.step (B := fun _ => true) (fun _ _ => rfl) h (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => .done rfl)⟩

omit [Fintype I] in
theorem Permit.pauli {W : Bits I → Product.Row (Sites I)}
    (p : Permit E (paletteMode r) W) :
    ∃ F : Sites I → Bool → Bra, PauliRows r F ∧ W = row F := by
  cases r
  · cases p with
    | xyz C => exact ⟨_,pauli_xyz C,rfl⟩
  cases p with
  | binary a => exact ⟨_,pauli_physical a,rfl⟩

theorem Plan.feedback (p : Hidden.Plan E (paletteMode r) v w k x y) : PauliTest r v w k x y := by
  induction p with
  | stop k t l u => exact .stop k t l u
  | random P d _ ih => exact .random P d ih
  | basis W h _ ih =>
    obtain ⟨F,f,rfl⟩ := h.pauli
    rw [seen_row,seen_row]
    exact .rows _ (fixed_pauli f) ih

theorem Enough.feedback {W : Bits I → Product.Row (Sites I)}
    (p : Permit E (paletteMode r) W) (h : Enough W v w k) :
    ∃ x y, PauliTest r v w k x y ∧ x.copies = (k:ℝ) ∧ y.copies = (k:ℝ) ∧ 2/3 ≤ success x y := by
  obtain ⟨x,y,t,d,g,s⟩ := h
  exact ⟨x,y,(t.plan p).feedback,d,g,s⟩

omit [Fintype I] in
theorem triad_included {j : ℕ} {L : Bits I → Sites I → Bool → Bra}
    (h : Route.Policy j PauliFrames L) : Route.Policy j (PauliRows false) L := by
  simpa only [Function.id_comp,id_eq] using
    h.map id id (fun _ => rfl) id (fun _ => pauli_frames) (fun _ _ _ e => e)

assert_kernel_only Plan.feedback
assert_kernel_only Enough.feedback
assert_kernel_only triad_included

end
end TetraStereo.Clar.Hidden
