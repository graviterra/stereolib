import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteMasks

/-! # A spectator dimer conserves its prefix law at every transition -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {h : Fin n → List Mask}

theorem rear_start (pad : Z) {a : Bool → Z → Bra} (f : ∀ i, Frame (a i)) :
    rear pad (fun _ => false) a (fun _ => pad) = 1 := by
  rw [rear,root_segment,residue_total f]

theorem rear_end (pad : Z) (a : Bool → Z → Bra) (z) :
    rear pad (fun _ => true) a z = ‖residue a z‖ * ‖residue a z‖ := by
  rw [rear,final_segment,sum_singleton]

theorem rear_step {A B : Bool → Bool} {a b : Bool → Z → Bra} (pad : Z) (y : Bool → Z)
    (f : ∀ i, Frame (a i)) (g : ∀ i, Frame (b i))
    (u : Extends A B) (e : ∀ i, A i = true → b i = a i) :
    (∑ t ∈ Batch.segment pad A y, rear pad B b t) = rear pad A a y := by
  let r : Batch.Plan Bool Z := ⟨pad,A,a,fun _ => b⟩
  have h : r.Valid := ⟨f,fun _ => g,fun _ => e⟩
  unfold rear
  rw [←segment_refine u]
  exact rear_eq h y

omit [Fintype I] [Fintype J] in
theorem Layout.rear_step (pad : Z) (y : Sites I → Z) (j)
    (f : l.Permitted F) (g : l.Permitted G)
    (u : Extends A B) (e : ∀ i, A i = true → G i = F i) :
    (∑ t ∈ Batch.segment pad ((l.groups A).2 j) ((l.groups y).2 j),
      rear pad ((l.groups B).2 j) ((l.groups G).2 j) t) =
      rear pad ((l.groups A).2 j) ((l.groups F).2 j) ((l.groups y).2 j) :=
  Hidden.rear_step pad _ (l.tail_frame f.1 j) (l.tail_frame g.1 j)
    (fun t => u (l.sites (.inr (j,t)))) (fun t => e (l.sites (.inr (j,t))))

assert_kernel_only Layout.rear_step

end
end TetraStereo.Clar.Hidden
