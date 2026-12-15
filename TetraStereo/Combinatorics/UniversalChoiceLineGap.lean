import TetraStereo.Combinatorics.UniversalCellAlgebraic
import TetraStereo.Combinatorics.UniversalCellThresholdBase

/-!
# Four finite samples for an arbitrary one-variable feasible set

Insert zero as a cut, even for constant formulas. Every feasible point
is either a cut or shares a cut-free interval with a root of one of
three more polynomials. Rolle supplies the bounded intervals. Shifting
an extreme cut by one supplies each unbounded interval.
-/

namespace TetraStereo.Combinatorics.Universal.Choice

open Polynomial Set Cell

def anchored (f : Formula Unit) : UP Unit := 0 :: cutProduct f

noncomputable def coverPoly (f : Formula Unit) : ℝ[X] :=
  UP.spec (fun _ => 0) (anchored f)

theorem coverPoly_spec (f : Formula Unit) :
    coverPoly f ≠ 0 ∧ 0 < (coverPoly f).natDegree ∧
    (coverPoly f).natDegree ≤ Energy.cutBound () f + 1 ∧ (coverPoly f).eval 0 = 0 := by
  obtain ⟨hn,hd,_⟩ := cutProduct_spec f
  have eq : coverPoly f = X * UP.spec (fun _ => 0) (cutProduct f) := by
    simp [coverPoly,anchored]
  rw [eq,natDegree_mul X_ne_zero hn,natDegree_X]
  exact ⟨mul_ne_zero X_ne_zero hn,by omega,by omega,by simp⟩

theorem gap_transfer (f : Formula Unit) {x y : ℝ} (hx : x ∈ ray f)
    (gap : ∀ t ∈ uIcc x y, (coverPoly f).eval t ≠ 0) : y ∈ ray f := by
  have cover : uIcc x y ⊆ interior (ray f) ∪ interior (ray f)ᶜ := by
    rw [← compl_frontier_eq_union_interior]
    intro t ht hfront
    have he := cut_at_frontier f t hfront
    rw [cutPolynomial,cutCoeffs,← eval_map_algebraMap,readCoeffs_map] at he
    exact gap t ht (by simp [coverPoly,anchored,he])
  by_contra hy
  have hx' : x ∈ interior (ray f) :=
    (cover left_mem_uIcc).resolve_right (fun h => interior_subset h hx)
  have hy' : y ∈ interior (ray f)ᶜ :=
    (cover right_mem_uIcc).resolve_left (fun h => hy (interior_subset h))
  obtain ⟨_,_,l,r⟩ := isPreconnected_uIcc _ _ isOpen_interior isOpen_interior cover
    ⟨x,left_mem_uIcc,hx'⟩ ⟨y,right_mem_uIcc,hy'⟩
  exact interior_subset r (interior_subset l)

theorem finite_sample (f : Formula Unit) {x : ℝ} (hx : x ∈ ray f) :
    (coverPoly f).eval x = 0 ∨
    (∃ y ∈ ray f, (derivative (coverPoly f)).eval y = 0) ∨
    (∃ y ∈ ray f, (coverPoly f).eval (y + 1) = 0) ∨
    (∃ y ∈ ray f, (coverPoly f).eval (y - 1) = 0) := by
  obtain ⟨hn,_,_,hz⟩ := coverPoly_spec f
  let p := coverPoly f
  let roots := p.roots.toFinset
  have mem (t : ℝ) : t ∈ roots ↔ p.eval t = 0 := by
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot]
  have ne : roots.Nonempty := ⟨0,(mem _).mpr hz⟩
  by_cases h : p.eval x = 0
  · exact .inl h
  right
  by_cases hl : ∃ t, t < x ∧ p.eval t = 0
  · by_cases hr : ∃ t, x < t ∧ p.eval t = 0
    · obtain ⟨y,hy,gap⟩ := critical_sample p hn x h hl hr
      exact .inl ⟨y,gap_transfer f hx gap,isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)⟩
    let m := roots.max' ne
    refine .inr (.inr ⟨m + 1,gap_transfer f hx ?_,by
      rw [add_sub_cancel_right]
      exact (mem m).mp (roots.max'_mem ne)⟩)
    intro t ht he
    rcases mem_uIcc.mp ht with ⟨l,_⟩|⟨l,_⟩
    · rcases l.eq_or_lt with rfl|lt
      · exact h he
      exact hr ⟨t,lt,he⟩
    exact (lt_add_one m).not_ge (l.trans (roots.le_max' t ((mem t).mpr he)))
  let m := roots.min' ne
  refine .inr (.inl ⟨m - 1,gap_transfer f hx ?_,by
    rw [sub_add_cancel]
    exact (mem m).mp (roots.min'_mem ne)⟩)
  intro t ht he
  rcases mem_uIcc.mp ht with ⟨_,r⟩|⟨_,r⟩
  · exact (sub_lt_self m zero_lt_one).not_ge ((roots.min'_le t ((mem t).mpr he)).trans r)
  rcases r.eq_or_lt with rfl|lt
  · exact h he
  exact hl ⟨t,lt,he⟩

assert_kernel_only coverPoly_spec
assert_kernel_only gap_transfer
assert_kernel_only finite_sample

end TetraStereo.Combinatorics.Universal.Choice
