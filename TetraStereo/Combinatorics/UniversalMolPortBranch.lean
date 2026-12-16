import TetraStereo.Combinatorics.UniversalMolPortSection
import TetraStereo.Combinatorics.UniversalMolPortSplit

/-!
# Binary constraints as a disjoint union of reversible choices

Each satisfying assignment determines one label on every edge. Within
that branch the root determines the assignment. Summing the simultaneous
return counts therefore counts each assignment once, even with loops,
parallel edges, and partial transitions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {E V I C : Type} {R : E → I → I → Prop}

def Satisfies (N : Network E V) (R : E → I → I → Prop) (x : V → I) : Prop :=
  ∀ e, R e (x (N.src e)) (x (N.dst e))

variable (N : Network E V) (s : Split R C)

theorem branch_unique (x : V → I) (h : Satisfies N R x) :
    ∃! label : E → C, Section N (s.choice label) x :=
  s.exact_choice (x ∘ N.src) (x ∘ N.dst) h

theorem branch_sound {label : E → C} {x : V → I} (h : Section N (s.choice label) x) :
    Satisfies N R x :=
  fun e => s.covers label e _ _ (h e)

noncomputable def branchEquiv :
    {x // Satisfies N R x} ≃ Σ label : E → C, {x // Section N (s.choice label) x} := by
  let forget : (Σ label : E → C, {x // Section N (s.choice label) x}) →
      {x // Satisfies N R x} := fun z => ⟨z.2.val, branch_sound N s z.2.property⟩
  refine (Equiv.ofBijective forget ⟨?_,?_⟩).symm
  · rintro ⟨l,x,hx⟩ ⟨k,y,hy⟩ eq
    have same : x = y := congrArg Subtype.val eq
    subst y
    have labels : l = k := (branch_unique N s x (branch_sound N s hx)).unique hx hy
    subst k
    rfl
  · rintro ⟨x,h⟩
    obtain ⟨label,ok,_⟩ := branch_unique N s x h
    exact ⟨⟨label,x,ok⟩,rfl⟩

theorem branch_iff :
    (∃ x, Satisfies N R x) ↔
      ∃ label i, ∀ e, run (s.choice label) (circuit N e) i = some i := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨label,ok,_⟩ := branch_unique N s x h
    exact ⟨label,x N.root,(loops_iff N _ _).mp ((section_iff N _ _).mp ⟨x,ok,rfl⟩)⟩
  · rintro ⟨label,i,tests⟩
    obtain ⟨x,ok,_⟩ := (section_iff N _ _).mpr ((loops_iff N _ _).mpr tests)
    exact ⟨x,branch_sound N s ok⟩

theorem branch_count [Fintype E] [DecidableEq E] [Fintype C] [Fintype I] [DecidableEq I] :
    Nat.card {x // Satisfies N R x} =
      ∑ label : E → C, trace (s.choice label) (edgeChecks N) := by
  letI : ∀ label : E → C, Finite {x // Section N (s.choice label) x} :=
    fun label => Finite.of_equiv _ (sectionEquiv N (s.choice label)).symm
  rw [Nat.card_congr (branchEquiv N s), Nat.card_sigma]
  exact Finset.sum_congr rfl fun label _ => section_count_edges N (s.choice label)

assert_kernel_only branch_unique
assert_kernel_only branch_sound
assert_kernel_only branchEquiv
assert_kernel_only branch_iff
assert_kernel_only branch_count
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
