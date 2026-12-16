import TetraStereo.Combinatorics.UniversalMolMirrorDeck
import TetraStereo.Combinatorics.UniversalMolMirrorLine

/-!
# A complete shape invariant without a group enumeration

A match is allowed to cross between different pair-colour tables.
The two families must occupy distinct sites internally. In this regime
even independent matches for every ordered pair suffice to reconstruct
one global colour-preserving correspondence.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck
open Universal.Choice.Orbit.Fingerprint
noncomputable section
open HexagonStrip MolIdeal
variable {I : Type} [Fintype I] {c d : Paint I} {p q : I → V}

theorem assemble (ip : Function.Injective p) (iq : Function.Injective q)
    {g : V → V} (iso : Michel.improper g)
    (h : ∀ i j, ∃ u v, g (p i) = q u ∧ g (p j) = q v ∧ c i j = d u v) :
    paired c d p q := by
  have points (i : I) : ∃ u, g (p i) = q u := by
    obtain ⟨u,_,e,_⟩ := h i i
    exact ⟨u,e⟩
  choose s e using points
  have inj : Function.Injective s := by
    intro i j eq
    exact ip (iso.1.injective (by rw [e,e,eq]))
  let σ := Equiv.ofBijective s ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨σ,?_,g,iso,e⟩
  intro i j
  obtain ⟨u,v,eu,ev,l⟩ := h i j
  change c i j = d (s i) (s j)
  rw [iq ((e i).symm.trans eu),iq ((e j).symm.trans ev),l]

theorem mirror_iff (ip : Function.Injective p) (iq : Function.Injective q) :
    signature false c p = signature true d q ↔ paired c d p q := by
  refine ⟨fun h => ?_,forward⟩
  rcases isEmpty_or_nonempty I with emp|non
  · exact ⟨Equiv.refl I,fun i => isEmptyElim i,Michel.reflection,Michel.reflection_improper,
      fun i => isEmptyElim i⟩
  obtain ⟨a,b,x,w⟩ := choose_frame p
  obtain ⟨A,B,X,t,m⟩ := match_frame h a b x
  obtain ⟨g,iso,e⟩ := w _ _ _ t
  refine assemble ip iq iso (fun i j => ?_)
  obtain ⟨u,v,eu,ev,l⟩ := m i j
  exact ⟨u,v,e _ _ eu,e _ _ ev,l⟩

def direct (c d : Paint I) (p q : I → V) : Prop :=
  ∃ σ : Equiv.Perm I, (∀ i j, c i j = d (σ i) (σ j)) ∧
    ∃ g : V → V, Isometry g ∧
      (∀ a b x y, Three.vol (g a) (g b) (g x) (g y) = Three.vol a b x y) ∧
      ∀ i, g (p i) = q (σ i)

private theorem twice (x : V) : Michel.reflection (Michel.reflection x) = x := by
  ext i
  fin_cases i <;> simp [Michel.reflection]

omit [Fintype I] in
private theorem reflect (c : Paint I) (p : I → V) :
    paired c c p (Michel.reflection ∘ p) :=
  ⟨Equiv.refl I,fun _ _ => rfl,Michel.reflection,Michel.reflection_improper,fun _ => rfl⟩

theorem direct_iff (ip : Function.Injective p) (iq : Function.Injective q) :
    signature false c p = signature false d q ↔ direct c d p q := by
  have iso := Michel.reflection_improper
  rw [forward (reflect d q),mirror_iff ip (iso.1.injective.comp iq)]
  constructor
  · rintro ⟨σ,h,g,i,e⟩
    refine ⟨σ,h,Michel.reflection ∘ g,iso.1.comp i.1,?_,?_⟩
    · intro a b x y
      simp only [Function.comp_apply,iso.2,i.2,neg_neg]
    intro j
    simp only [Function.comp_apply,e,twice]
  rintro ⟨σ,h,g,i,v,e⟩
  refine ⟨σ,h,Michel.reflection ∘ g,⟨iso.1.comp i,?_⟩,?_⟩
  · intro a b x y
    simp only [Function.comp_apply,iso.2,v]
  intro j
  simp only [Function.comp_apply,e]

assert_kernel_only assemble
assert_kernel_only mirror_iff
assert_kernel_only direct_iff

end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck

