import TetraStereo.Combinatorics.UniversalMolClarSupportOrientation
import TetraStereo.Combinatorics.UniversalMolClarSupportIsolation

/-! # One basis state for each perfect matching

For a nonbipartite graph there is no fixed global orientation of all
partners by a bicoloring. Instead we orient each *matching* using any
fixed numbering of the vertices. The resulting states span on every
finite graph and form a basis under 2-degeneracy.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical
noncomputable section
variable {V : Type*} {E D : V → V → Prop} {p : V → V}

def edges (p : V → V) (i a : V) := p i = a

theorem edges_two (p : V → V) : TwoDegenerate (edges p) := by
  intro S n
  obtain ⟨i,m⟩ := n
  refine ⟨i,m,le_trans (card_le_one.mpr ?_) (by decide)⟩
  intro a ha b hb
  have h : p i = a := (mem_neighbours.mp ha).2.2.1
  exact h.symm.trans (mem_neighbours.mp hb).2.2.1

theorem Covers.edges {S : Finset V} (hp : Covers E S p) : Covers (Support.edges p) S p := by
  intro i hi
  obtain ⟨m,l,t⟩ := hp i hi
  exact ⟨m,⟨l.1,rfl,t⟩,t⟩

theorem span_mono [DecidableEq V] (sub : ∀ i a, D i a → E i a) (S : Finset V) :
    span D S ≤ span E S := by
  refine Submodule.span_mono ?_
  intro f h
  change Product D S f at h
  change Product E S f
  induction h with
  | nil => exact Product.nil
  | step hi ha e _ ih =>
    exact Product.step hi ha
      ⟨e.1,sub _ _ e.2.1,sub _ _ e.2.2⟩ ih

variable [Fintype V]

def colors (p : V → V) (i : V) : Bool :=
  decide (Fintype.equivFin V i < Fintype.equivFin V (p i))

theorem colors_edges (p : V → V) : Colours (edges p) (colors p) := by
  intro i a h
  obtain ⟨ne,h,k⟩ := h
  change p i = a at h
  change p a = i at k
  have n := (Fintype.equivFin V).injective.ne ne
  rcases lt_or_gt_of_ne n with e | e <;> simp [colors,h,k,e,not_lt_of_ge e.le]

def state (P : MatchingOn E) := canonical (colors P.val) univ P.val

theorem state_support (P : MatchingOn E) (x : Spin V) :
    state P x ≠ 0 ↔ Fits univ P.val x := by
  have n : signOf (colors P.val) univ x ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    cases colors P.val i <;> cases x i <;> simp [localSign,parity]
  by_cases h : Fits univ P.val x <;> simp [state,canonical,n,h]

variable [DecidableEq V]

theorem state_mem (P : MatchingOn E) : state P ∈ span E univ := by
  apply span_mono (D := edges P.val) _ univ
  · exact P.property.edges.canonical_mem (colors_edges P.val)
  intro i a h
  change P.val i = a at h
  subst a
  exact (P.property i (mem_univ _)).2.1.2.1

theorem states_span (E : V → V → Prop) :
    span E univ = Submodule.span ℂ (Set.range (state (E := E))) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro f h
    obtain ⟨p,hp,hf⟩ := Product.matching h
    have mem : f ∈ span (edges p) univ :=
      (support_iff (edges_two p)).mpr ⟨fun x n => ⟨p,hp.edges,(hf x).mp n⟩,Product.zero h⟩
    rw [orient_span (colors_edges p)] at mem
    refine Submodule.span_mono ?_ mem
    rintro _ ⟨q,hq,rfl⟩
    have eq : p = q := funext fun i => (hq i (mem_univ _)).2.1.2.1
    exact ⟨⟨p,hp⟩,by rw [← eq];rfl⟩
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr state_mem)

theorem states_independent (d : TwoDegenerate E) : LinearIndependent ℂ (state (E := E)) :=
  independent d state state_support

theorem dimension (d : TwoDegenerate E) :
    Module.finrank ℂ (span E univ) = Fintype.card (MatchingOn E) := by
  rw [states_span]
  exact finrank_span_eq_card (states_independent d)

assert_kernel_only states_span
assert_kernel_only states_independent
assert_kernel_only dimension
end
end TetraStereo.Clar.Support
