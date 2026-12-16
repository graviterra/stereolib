import TetraStereo.Combinatorics.UniversalMolMirrorReconstruct

/-!
# A finite vector that changes sign with handedness

The coefficients agree on proper matches including a change in atom
order. They reverse on improper matches. Their simultaneous zero set
is exactly the rigidly achiral locus of injective poses.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck
open Universal.Choice.Orbit.Fingerprint
noncomputable section
open HexagonStrip MolIdeal
variable {I : Type} [Fintype I] {c d : Paint I} {p q : I → V}

def channel (c : Paint I) (p : I → V) (j : ℕ) :=
  (signature false c p).getD j 0 - (signature true c p).getD j 0

def signed (c : Paint I) (p : I → V) : Fin (size (Fintype.card I)) → ℝ :=
  fun j => channel c p j

omit [Fintype I] in
theorem reflect_pair (h : paired c d p q) :
    paired c d (Michel.reflection ∘ p) (Michel.reflection ∘ q) := by
  obtain ⟨σ,l,g,o,e⟩ := h
  have iso := Michel.reflection_improper
  refine ⟨σ,l,Michel.reflection ∘ g ∘ Michel.reflection,
    ⟨iso.1.comp (o.1.comp iso.1),?_⟩,?_⟩
  · intro a b x y
    simp only [Function.comp_apply,iso.2,o.2,neg_neg]
  intro i
  have twice (x : V) : Michel.reflection (Michel.reflection x) = x := by
    ext j
    fin_cases j <;> simp [Michel.reflection]
  simp only [Function.comp_apply,twice,e]

theorem reversed (c : Paint I) (p : I → V) :
    signature false c (Michel.reflection ∘ p) = signature true c p ∧
    signature true c (Michel.reflection ∘ p) = signature false c p := by
  refine ⟨forward ⟨Equiv.refl I,fun _ _ => rfl,Michel.reflection,Michel.reflection_improper,?_⟩,
    (forward ⟨Equiv.refl I,fun _ _ => rfl,Michel.reflection,Michel.reflection_improper,
      fun _ => rfl⟩).symm⟩
  intro i
  ext j
  fin_cases j <;> simp [Michel.reflection]

theorem reverse_sign (h : paired c d p q) : signed c p = -signed d q := by
  have other := forward (reflect_pair h)
  rw [(reversed c p).1,(reversed d q).2] at other
  funext j
  simp only [signed,channel,other,forward h,Pi.neg_apply,neg_sub]

theorem same_sign (h : direct c d p q) : signed c p = signed d q := by
  obtain ⟨σ,l,g,o,v,e⟩ := h
  have iso := Michel.reflection_improper
  have pair : paired c d p (Michel.reflection ∘ q) := by
    refine ⟨σ,l,Michel.reflection ∘ g,⟨iso.1.comp o,?_⟩,?_⟩
    · intro a b x y
      simp only [Function.comp_apply,iso.2,v]
    intro i
    simp only [Function.comp_apply,e]
  rw [reverse_sign pair]
  funext j
  simp only [signed,channel,(reversed d q).1,(reversed d q).2,Pi.neg_apply,neg_sub]

theorem zero_iff (ip : Function.Injective p) :
    signed c p = 0 ↔ paired c c p p := by
  rw [← mirror_iff ip ip]
  constructor
  · intro z
    apply List.ext_getElem ((length ..).trans (length ..).symm)
    intro j hj hk
    have v := congrFun z ⟨j,by rwa [length] at hj⟩
    change channel c p j = 0 at v
    simpa only [channel,List.getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,
      Option.getD_some,sub_eq_zero] using v
  intro e
  funext j
  simp [signed,channel,e]

assert_kernel_only reverse_sign
assert_kernel_only same_sign
assert_kernel_only zero_iff

end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck

