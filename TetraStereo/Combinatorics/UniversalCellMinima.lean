import TetraStereo.Combinatorics.UniversalCellLandscape
import TetraStereo.Combinatorics.UniversalCellGraphMeterEdge

/-!
# Energies at all relative local minima, including flat minima

At level a the minimizing points are exactly the allowed points of
the weak sublevel outside the closure of the strict sublevel.
We can therefore reuse the very same closure test as for graph edges.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open Energy Energy.Scale Energy.ComponentCount Set Polynomial

variable {α : Type} [DecidableEq α] (xs : List α) (D : Formula α) (p : Potential α)

def strictBody (f : Formula (α ⊕ Unit)) : Formula (Unit ⊕ (α ⊕ Unit)) :=
  .and (.lt (.var (.inl ())) (.var (.inr (.inr ()))))
    (f.rename (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl))

def strictLevel (f : Formula (α ⊕ Unit)) := someF [()] (.inr ()) (strictBody f)

theorem strictLevel_eq (a : ℝ) :
    fibre (strictLevel (levelFamily D p)) (fun _ => a) =
      {x ∈ region D p | p.val x < a} := by
  ext x
  rw [fibre,mem_setOf_eq,strictLevel,someF_iff [()] (by simp)]
  have h (s : Unit → ℝ) :
      (strictBody (levelFamily D p)).Holds (Sum.elim s (Sum.elim x (fun _ => a))) ↔
        s () < a ∧ x ∈ below D p (s ()) := by
    have he : Sum.elim s (Sum.elim x (fun _ : Unit => a)) ∘
        Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl = Sum.elim x (fun _ => s ()) := by
      funext i
      cases i <;> rfl
    rw [strictBody,Formula.Holds,Formula.holds_rename,he,Param.level_fibre]
    rfl
  simp_rw [h]
  exact ⟨fun ⟨_,ht,hx⟩ => ⟨hx.1,hx.2.trans_lt ht⟩,
    fun hx => ⟨fun _ => p.val x,hx.2,hx.1,le_rfl⟩⟩

def wells : Formula Unit :=
  let f := levelFamily D p
  someF xs () (f.and (limitF xs () (strictLevel f)).not)

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem wells_eq : ray (wells xs D p) = minValues (region D p) p.val := by
  ext a
  have e : fibre (levelFamily D p) (fun _ => a) = below D p a := (Param.level_fibre D p a).symm
  rw [ray,mem_setOf_eq,wells,someF_iff xs full]
  apply exists_congr
  intro x
  rw [Formula.Holds,Formula.Holds,limitF_iff xs full,strictLevel_eq,Metric.mem_closure_iff]
  change (x ∈ fibre (levelFamily D p) (fun _ => a) ∧ _) ↔ _
  rw [e,local_iff]
  push Not
  constructor
  · rintro ⟨⟨hx,le⟩,r,hr,h⟩
    have ge : a ≤ p.val x := le_of_not_gt fun lt =>
      (h x ⟨hx,lt⟩).not_gt (by simpa using hr)
    exact ⟨hx,le.antisymm ge,r,hr,fun y hy hd => le.trans
      (le_of_not_gt fun lt => (h y ⟨hy,lt⟩).not_gt hd)⟩
  rintro ⟨hx,rfl,r,hr,h⟩
  exact ⟨⟨hx,le_rfl⟩,r,hr,fun y hy => le_of_not_gt fun hd => hy.2.not_ge (h y hy.1 hd)⟩

theorem wells_finite :
    let M := minValues (region D p) p.val
    M.Finite ∧ M.ncard ≤ cutBound () (wells xs D p) ∧ ∀ a ∈ M, IsAlgebraic ℚ a := by
  have hc := minValues_countable (region D p) p.val
  have eq (m : ℝ) (_ : m ∈ (univ : Set ℝ)) :
      m ∈ minValues (region D p) p.val ↔
        (wells xs D p).Holds (Function.update (fun _ => 0) () m) := by
    have e : Function.update (fun _ : Unit => (0:ℝ)) () m = fun _ => m := by
      funext j; cases j; simp
    rw [e,← wells_eq xs D p full]
    rfl
  have bound := countable_slice_bound () (fun _ => 0) hc isOpen_univ (wells xs D p) eq
  rw [inter_univ] at bound
  exact ⟨bound.1,bound.2,fun m hm => ⟨_,(cutPolynomial_spec (wells xs D p)).1,
    (cutPolynomial_aeval (wells xs D p) m).mpr
      (countable_slice_subset () (fun _ => 0) hc isOpen_univ (wells xs D p) eq ⟨hm,trivial⟩)⟩⟩

assert_kernel_only strictLevel_eq
assert_kernel_only wells_eq
assert_kernel_only wells_finite
end TetraStereo.Combinatorics.Universal.Cell
