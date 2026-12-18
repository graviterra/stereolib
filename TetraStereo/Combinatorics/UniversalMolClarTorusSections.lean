import TetraStereo.Combinatorics.UniversalMolClarTorusLocal

/-! # Each one-block section belongs to the two-dimensional local code

Support confinement is applied to the disjoint graph only. Every matching
in that smaller graph splits into a Cartesian stack, so taking a section
preserves membership in the local matching span.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Matching
variable {h : ℕ} {p : Perm (Idx h)} {f : State h → ℂ}

def splice (x : State h) (j : Fin h) (y : Circle.State) :=
  (separateBlocks h).symm (Function.update (slice x) j y)

theorem slice_splice (x : State h) (j : Fin h) (y : Circle.State) :
    slice (splice x j y) = Function.update (slice x) j y :=
  (separateBlocks h).apply_symm_apply _

@[simp] theorem slice_here (x : State h) (j : Fin h) (y : Circle.State) :
    slice (splice x j y) j = y := by simp [slice_splice]

theorem slice_there (x : State h) {i j : Fin h} (n : i ≠ j) (y : Circle.State) :
    slice (splice x j y) i = slice x i := by simp [slice_splice,n]

@[simp] theorem splice_same (x : State h) (j : Fin h) :
    splice x j (slice x j) = x := by
  apply (separateBlocks h).injective
  exact (slice_splice _ _ _).trans (Function.update_eq_self _ _)

theorem separate_first (t : Allowed (inside h) p) (a : Idx h) : (p a).1 = a.1 :=
  (t a).1.symm

theorem separate_inverse (t : Allowed (inside h) p) (a : Idx h) : (p.symm a).1 = a.1 := by
  have e := (t (p.symm a)).1
  rwa [apply_symm_apply] at e

def component (t : Allowed (inside h) p) (j : Fin h) : Perm Circle.Site where
  toFun i := (p (j,i)).2
  invFun i := (p.symm (j,i)).2
  left_inv i := by
    have e : (j,(p (j,i)).2) = p (j,i) := Prod.ext (separate_first t (j,i)).symm rfl
    dsimp only
    rw [e,symm_apply_apply]
  right_inv i := by
    have e : (j,(p.symm (j,i)).2) = p.symm (j,i) := Prod.ext (separate_inverse t (j,i)).symm rfl
    dsimp only
    rw [e,apply_symm_apply]

theorem component_allowed (t : Allowed (inside h) p) (j : Fin h) :
    Allowed Patch50.G.edge (component t j) := fun i => (t (j,i)).2

theorem stack_component (t : Allowed (inside h) p) : stack (component t) = p := by
  exact Equiv.ext fun a => Prod.ext (separate_first t a).symm rfl

theorem product_section (a : Fin h → PatchVector) (x : State h) (j : Fin h) :
    (fun y => ∏ i, a i (slice (splice x j y) i)) =
      (∏ i ∈ univ.erase j, a i (slice x i)) • a j := by
  funext y
  rw [← prod_erase_mul _ _ (mem_univ j),slice_here,Pi.smul_apply,smul_eq_mul]
  congr 1
  exact prod_congr rfl fun _ m => by rw [slice_there _ (mem_erase.mp m).1]

theorem component_section (t : Allowed (inside h) p) (x : State h) (j : Fin h) :
    (fun y => Bonds.bond p (splice x j y)) ∈
      Support.span (Support.graph Patch50.G.edge) univ := by
  have a (z : State h) : Bonds.bond p z = ∏ i, Bonds.bond (component t i) (slice z i) :=
    (congrArg (fun q => Bonds.bond q z) (stack_component t).symm).trans (bond_stack _ z)
  simp only [a]
  rw [product_section (fun i => Bonds.bond (component t i))]
  exact Submodule.smul_mem _ _ (bond_mem (component_allowed t _))

theorem section_sum {I H : Type*} [Fintype I] {G : I → I → Prop}
    {T : Submodule ℂ (H → ℂ)} (a : Coeff G) (z : H → Bits I)
    (m : ∀ P : Drawing G, (fun y => Bonds.bond P.val (z y)) ∈ T) :
    (fun y => Support.synthesize a (z y)) ∈ T := by
  have e : (fun y => Support.synthesize a (z y)) =
      ∑ P : Drawing G, a P • (fun y => Bonds.bond P.val (z y)) := by
    funext y
    simp [Support.synthesize,sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun P _ => Submodule.smul_mem _ _ (m P)

def OnCode (f : State h → ℂ) :=
  ∀ x, f x ≠ 0 → ∃ s : Label h, code s x ≠ 0

def Sections (f : State h → ℂ) :=
  ∀ (x : State h) (j : Fin h), LocalCode (fun y => f (splice x j y))

theorem sections (m : f ∈ Support.span (Support.graph (inside h)) univ) (s : OnCode f) :
    Sections f := by
  intro x j
  apply local_code
  · obtain ⟨a,rfl⟩ := Support.physical_iff.mp m
    exact section_sum a (splice x j) (fun p => component_section p.property x j)
  · intro y u v
    by_contra n
    obtain ⟨b,e⟩ := s _ n
    apply e
    refine prod_eq_zero (mem_univ j) ?_
    rw [slice_here]
    cases b j <;> assumption

assert_kernel_only stack_component
assert_kernel_only component_section
assert_kernel_only sections
end
end TetraStereo.Clar.Torus
