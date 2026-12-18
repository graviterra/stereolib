import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteDimer

/-! # Tensorization of the potential despite global feedback between rounds -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {h : Fin n → List Mask}

omit [Fintype I] [Fintype J] in
theorem Layout.tile_step (pad : Z) (y : Sites I → Z) (i)
    (f : l.Permitted F) (g : l.Permitted G) (p : l.Paths A (k+1) h)
    (u : Extends A B) (e : ∀ i, A i = true → G i = F i) :
    (∑ t ∈ Batch.segment pad ((l.groups A).1 i) ((l.groups y).1 i),
      Route.score pad (l.nextPath B h i) ((l.groups G).1 i) t) ≤
      Route.score pad (h i) ((l.groups F).1 i) ((l.groups y).1 i) := by
  have b : curr (h i) ⊆ l.partOf B i := by rw [p.curr_eq]; exact l.part_grow u i
  have d (t) (a : t ∈ curr (h i)) :
      (l.groups G).1 i t = (l.groups F).1 i t := by
    rw [p.curr_eq] at a
    exact e (l.sites (.inl (i,t))) (mem_filter.mp a).2
  have t := step_score pad ((l.groups y).1 i) (l.head_frame f.1 i)
    (l.head_frame g.1 i) (p.nested i) b d
  rw [p.curr_eq,l.part_labels] at t
  exact t

theorem Layout.capital_step (pad : Z) (y : Sites I → Z)
    (f : l.Permitted F) (g : l.Permitted G) (p : l.Paths A (k+1) h)
    (u : Extends A B) (e : ∀ i, A i = true → G i = F i)
    (last : k = 0 → B = fun _ => true) :
    (∑ t ∈ Batch.segment pad A y, l.capital pad (l.nextPath B h) B G t) ≤
      l.capital pad h A F y := by
  let T i := Route.score pad (l.nextPath B h i) ((l.groups G).1 i)
  let U j := rear pad ((l.groups B).2 j) ((l.groups G).2 j)
  apply le_trans (l.segment_total pad A y T U).le
  have d := l.next_paths p u
  have a (i) (t) : 0 ≤ T i t := by
    apply score_nonnegative pad t (l.head_frame g.1 i) (g.2 i)
      (d.nested i) k (d.length i)
    intro s
    rw [d.curr_eq,last s,l.part_all]
  simp only [U,l.rear_step pad y _ f g u e]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun i _ => sum_nonneg (fun t _ => a i t))
      (fun i _ => l.tile_step pad y i f g p u e))
    (prod_nonneg fun _ _ => rear_ge _ _ _ _)

assert_kernel_only Layout.capital_step

end
end TetraStereo.Clar.Hidden
