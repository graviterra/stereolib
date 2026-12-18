import TetraStereo.Combinatorics.UniversalMolClarPlaneWitness
import TetraStereo.Combinatorics.UniversalMolClarTrioMinimum

/-! # Exactly three distinct spin axes are necessary

Even an unlimited collection of experiments using at most two
axes per copy misses the same two pure states. Both axes may be
changed between copies and the choice may vary from site to site.
-/
namespace TetraStereo.Clar.Plane
open Product Quantum Inertia Matching Finset
open scoped ComplexConjugate Classical
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop}

def Binary (W : Row (Sites I)) :=
  ∃ A B : Axis, Ortho A ∧ Ortho B ∧ ∀ i, Uses A B (W i)

def Fails (E : I → I → Prop) :=
  ∃ U V : Ens (Bits I) 1, Support.Drawn E U ∧ Support.Drawn E V ∧
    energy U = 1 ∧ energy V = 1 ∧ gram U ≠ gram V ∧
    ∀ W : Row (Sites I), Binary W → Quantum.read U (effect W) = Quantum.read V (effect W)

theorem two_axes (c : Chart E) (n : 1 < Fintype.card (Drawing E)) : Fails E := by
  obtain ⟨P,Q,ne⟩ := Fintype.one_lt_card_iff.mp n
  obtain ⟨U,V,a,b,u,v,g,k⟩ := witness c ne
  refine ⟨U,V,a,b,u,v,g,?_⟩
  rintro W ⟨A,B,h,t,w⟩
  exact k W (of_two h t w)

theorem sharp (c : Chart E) (n : 1 < Fintype.card (Drawing E)) :
    Fails E ∧
    (∀ j : Fin 3, Ortho (Trio.gate j)) ∧
    (∃ f : Sites I → Fin 3, ∀ z i, Trio.setting c z i = Trio.gate (f i) (z i)) ∧
    (∃ S : Finset (Bits I), S.card = Fintype.card (Drawing E)^2 - 1 ∧
      Four.Complete E (fun z : ↥S => Trio.observe c z.val)) := by
  refine ⟨two_axes c n,?_,⟨Trio.shade c,fun _ _ => rfl⟩,Trio.minimum c⟩
  intro j a b
  simpa [Fintype.sum_bool,inner,add_comm] using Trio.orthogonal j a b

assert_kernel_only two_axes
assert_kernel_only sharp
end
end TetraStereo.Clar.Plane
