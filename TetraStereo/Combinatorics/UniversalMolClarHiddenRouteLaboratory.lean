import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteDirections

/-! # Laboratory testing limits with three adaptive stages of real rows or Paulis -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {h : Fin n → List Mask}
  {y : Sites I → Z} {L : (Sites I → Z) → Sites I → Z → Bra}

def PauliFrames {V : Type*} (G : V → Bool → Bra) := ∃ C, Palette G C

theorem pauli_unit {V : Type*} {G : V → Bool → Bra} (g : PauliFrames G) : ∀ i, Frame (G i) :=
  g.choose_spec.frame

omit [Fintype I] [Fintype J] in
theorem Layout.real_permitted (g : RealFrames F) : l.Permitted (gauge F) := by
  have e : RealFrames (gauge F) := by
    refine ⟨gauge_frame g.1,?_⟩
    rintro (i|i) z b <;> cases b <;>
      simp only [gauge,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,↓reduceIte,map_neg,g.2]
  exact ⟨e.1,fun j => real_good ⟨l.head_frame e.1 j,fun i => e.2 (l.sites (.inl (j,i)))⟩⟩

omit [Fintype I] [Fintype J] in
theorem Layout.pauli_permitted {G : Sites I → Bool → Bra}
    (g : PauliFrames G) : l.Permitted (gauge G) := by
  obtain ⟨C,c⟩ := g
  have e := gauge_palette c
  exact ⟨e.frame,fun j => palette_good (C := (l.groups C).1 j)
    ⟨l.head_frame e.frame j,fun i => e.pin (l.sites (.inl (j,i)))⟩⟩

omit [Fintype I] [Fintype J] [Fintype Z] in
theorem gauge_local (F G : Sites I → Z → Bra) (i) (e : F i = G i) : gauge F i = gauge G i := by
  cases i <;> simp only [gauge,Sum.elim_inl,Sum.elim_inr,e]

theorem Layout.from_lab {ok : (Sites I → Z → Bra) → Prop} (t : Policy 3 ok L)
    (p : ∀ G, ok G → l.Permitted (gauge G)) :
    variation (pathTable L (l.cat false)) (pathTable L (l.cat true)) ≤ Route.bound ^ n := by
  have e := t.map id id (fun _ => rfl) gauge p gauge_local
  simpa only [gauge_gauge,Function.id_comp] using l.policy_variation e

theorem Layout.real_frames (t : Policy 3 RealFrames L) :
    variation (pathTable L (l.cat false)) (pathTable L (l.cat true)) ≤ Route.bound ^ n :=
  l.from_lab t (fun _ => l.real_permitted)

theorem Layout.pauli_frames {K : Bits I → Sites I → Bool → Bra} (t : Policy 3 PauliFrames K) :
    variation (pathTable K (l.cat false)) (pathTable K (l.cat true)) ≤ Route.bound ^ n :=
  l.from_lab t (fun _ => l.pauli_permitted)

assert_kernel_only Layout.real_frames
assert_kernel_only Layout.pauli_frames

end
end TetraStereo.Clar.Hidden
