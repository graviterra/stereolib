import TetraStereo.Combinatorics.UniversalMolClarSixRankMirror

/-! # A matching-target supplement needs only to separate conjugates in its code
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Quantum Inertia Matching Support
variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop} {k : ℕ}

theorem matching_criterion (c : Chart E) (p : 7*Fintype.card (Drawing E) < 4*k) :
    Adequate E k ↔ ConjugateMenu (spanMap E) k := by
  constructor
  · rintro ⟨B,_,v⟩
    refine ⟨fun j => B j (fun _ => false),?_⟩
    intro x y r e
    have t : Menu.Rivals (spanMap E x) (spanMap E y) := Bethe.transfer r
    refine t.different (v _ _ (drawn_target x) t.products fun j => ?_)
    rw [read_product,read_product]
    exact e j
  rintro ⟨W,s⟩
  obtain ⟨Y,_,h,r⟩ := perturb_complete (Bethe.span_real E) (synthesize_inj c)
    (by simpa using p) s isOpen_univ (Set.mem_univ _)
  refine ⟨fun j => realize (Y j),fun _ =>
    ⟨fun _ _ => rfl,fun _ => Selection.orthogonal _⟩,?_⟩
  intro f g a b t
  have z := a.confine_x c (have_z b) (have_x b)
  obtain ⟨x,rfl⟩ := drawn_vector.mp a
  obtain ⟨y,rfl⟩ := drawn_vector.mp z
  refine h x y (fun _ m => real_data b m) fun j => ?_
  apply normalize_tie (fun l => r j l false)
  have e := t j
  rw [read_product,read_product] at e
  exact e

theorem matching_local (c : Chart E) (p : 7*Fintype.card (Drawing E) < 4*k) :
    Adequate E k ↔ LocalSupplement (spanMap E) k :=
  (matching_criterion c p).trans (criterion (Bethe.span_real E) (synthesize_inj c) p).symm

assert_kernel_only matching_criterion
assert_kernel_only matching_local
end
end TetraStereo.Clar.Six.Rank
