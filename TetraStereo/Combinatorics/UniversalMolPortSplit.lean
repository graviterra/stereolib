import TetraStereo.Combinatorics.UniversalMolPortBasic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Splitting arbitrary binary constraints into reversible choices

Encode each state by its index on a cyclic list. For a fixed edge, the
difference of output and input indices labels a partial bijection:
try the indicated shift and check the original relation. Every allowed
pair selects exactly one shift. No state, edge or fibre need exist.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {E I C : Type} {n : ℕ}

structure Split (R : E → I → I → Prop) (C : Type) where
  choice : (E → C) → System E I
  covers : ∀ (label : E → C) e i j, (choice label).step (e,false) i = some j → R e i j
  exact_choice : ∀ (x y : E → I), (∀ e, R e (x e) (y e)) →
    ∃! label : E → C, ∀ e, (choice label).step (e,false) (x e) = some (y e)

private def of_code (R : E → I → I → Prop) (key : E → I → I → C)
    (choice : (E → C) → System E I)
    (spec : ∀ l e i j, (choice l).step (e,false) i = some j ↔ R e i j ∧ l e = key e i j) :
    Split R C where
  choice := choice
  covers l e i j h := ((spec l e i j).mp h).1
  exact_choice x y h := by
    refine ⟨fun e => key e (x e) (y e),fun e => (spec ..).mpr ⟨h e,rfl⟩,?_⟩
    exact fun l hl => funext fun e => ((spec l e _ _).mp (hl e)).2

section Shift
variable (code : I ≃ Fin n) (r : E → I → I → Bool) (label : E → Fin n)

private def shift : E × Bool → I → Option I
  | (e,false),i =>
    let j := code.symm (label e + code i)
    if r e i j then some j else none
  | (e,true),j =>
    let i := code.symm (code j - label e)
    if r e i j then some i else none

private theorem forward (e : E) (i j : I) :
    shift code r label (e,false) i = some j ↔ r e i j = true ∧ label e = code j - code i := by
  letI : NeZero n := ⟨((Nat.zero_le _).trans_lt (code i).isLt).ne'⟩
  have eq : code.symm (label e + code i) = j ↔ label e = code j - code i := by
    rw [Equiv.symm_apply_eq,eq_sub_iff_add_eq]
  rw [← eq]
  by_cases a : code.symm (label e + code i) = j <;> simp [shift,a]

private theorem backward (e : E) (i j : I) :
    shift code r label (e,true) j = some i ↔ r e i j = true ∧ label e = code j - code i := by
  letI : NeZero n := ⟨((Nat.zero_le _).trans_lt (code i).isLt).ne'⟩
  have eq : code.symm (code j - label e) = i ↔ label e = code j - code i := by
    rw [Equiv.symm_apply_eq,sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm (code i)]
    exact eq_comm
  rw [← eq]
  by_cases a : code.symm (code j - label e) = i <;> simp [shift,a]

private def by_shift : System E I where
  step := shift code r label
  back := by
    rintro ⟨e,_|_⟩ i j
    · exact (forward code r label e i j).trans (backward code r label e i j).symm
    exact (backward code r label e j i).trans (forward code r label e j i).symm

/-- An explicit indexing gives executable transitions even on a non-numeric state type. -/
def splitEquiv : Split (fun e i j => r e i j = true) (Fin n) :=
  of_code _ (fun _ i j => code j - code i) (by_shift code r) (forward code r)

theorem splitEquiv_iff (e : E) (i j : I) :
    ((splitEquiv code r).choice label).step (e,false) i = some j ↔
      r e i j = true ∧ label e = code j - code i :=
  forward code r label e i j

end Shift

def splitFin (r : E → Fin n → Fin n → Bool) :
    Split (fun e i j => r e i j = true) (Fin n) :=
  splitEquiv (Equiv.refl _) r

theorem splitFin_iff (r : E → Fin n → Fin n → Bool) (label : E → Fin n)
    (e : E) (i j : Fin n) :
    ((splitFin r).choice label).step (e,false) i = some j ↔
      r e i j = true ∧ label e = j - i :=
  splitEquiv_iff (Equiv.refl _) r label e i j

/-- Existence for arbitrary relations. The chosen indexing and the decision
procedure for the relation can both be noncomputable. -/
noncomputable def split [Fintype I] (R : E → I → I → Prop) : Split R (Fin (Fintype.card I)) := by
  classical
  exact of_code R (fun _ i j => Fintype.equivFin I j - Fintype.equivFin I i)
    ((splitEquiv (Fintype.equivFin I) (fun e i j => decide (R e i j))).choice)
    (by intro l e i j; rw [splitEquiv_iff,decide_eq_true_eq])

section Single
variable (R : E → I → I → Prop)
    (outgoing : ∀ e i j k, R e i j → R e i k → j = k)
    (incoming : ∀ e i j k, R e i k → R e j k → i = j)

private noncomputable def lookup (P : I → Prop) : Option I := by
  classical
  exact if h : ∃ i, P i then some h.choose else none

private theorem lookup_iff (P : I → Prop) (uniq : ∀ i j, P i → P j → i = j) (i : I) :
    lookup P = some i ↔ P i := by
  classical
  unfold lookup
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec,uniq _ _ h.choose_spec⟩
  rename_i h
  exact iff_of_false (by simp) (fun hi => h ⟨i,hi⟩)

private noncomputable def single : System E I where
  step a i := if a.2 then lookup (fun j => R a.1 j i) else lookup (R a.1 i)
  back := by
    have pair (e : E) (i j : I) : lookup (R e i) = some j ↔ lookup (fun x => R e x j) = some i :=
      (lookup_iff _ (outgoing e i) j).trans
        (lookup_iff _ (fun a b => incoming e a b j) i).symm
    rintro ⟨e,_|_⟩ i j
    · exact pair e i j
    exact (pair e j i).symm

/-- A relation functional in both directions needs just one branch. -/
noncomputable def splitUnit : Split R Unit :=
  of_code R (fun _ _ _ => ()) (fun _ => single R outgoing incoming) (by
    intro l e i j
    change lookup (R e i) = some j ↔ R e i j ∧ l e = ()
    simp [lookup_iff _ (outgoing e i)])

theorem splitUnit_iff (label : E → Unit) (e : E) (i j : I) :
    ((splitUnit R outgoing incoming).choice label).step (e,false) i = some j ↔ R e i j :=
  lookup_iff _ (outgoing e i) j

end Single

assert_kernel_only splitEquiv_iff
assert_kernel_only splitFin_iff
assert_kernel_only split
assert_kernel_only splitUnit_iff

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
