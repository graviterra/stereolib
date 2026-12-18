import TetraStereo.Combinatorics.UniversalMolClarSixFrameClosed

/-! # Strong completion by a small algebraically independent perturbation
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {m : ℕ} {S : Finset ℂ}

def Above (S : Finset ℂ) := ∀ z ∈ S, 0 < Complex.im z

def RealSection (m : ℕ) (S : Finset ℂ) :=
  ∀ P Q : ℂ[X], P.natDegree ≤ m → Q.natDegree ≤ m → Reflect P → Reflect Q →
    Free P Q → ¬Silent P Q S

structure Strong (m : ℕ) (S : Finset ℂ) : Prop where
  size : S.card = 2*m-2
  above : Above S
  plane : RealSection m S
  generic : ∀ k, ∀ T ⊆ S, 2*k ≤ T.card + 1 → EmptySection k T

theorem real_iff {J : Type*} [Fintype J] (Z : J → ℂ) :
    RealSection m (univ.image Z) ↔ ¬Bad m Z := by
  constructor
  · rintro e ⟨⟨u,v⟩,h,i,j,p⟩
    refine e _ _ (body_degree u) (body_degree v) (body_real _) (body_real _) p.free ?_
    intro z a
    obtain ⟨l,_,rfl⟩ := mem_image.mp a
    exact h l
  intro t P Q p q r w h s
  obtain ⟨u,v,l,a⟩ := boxed h p q r w s
  exact t ⟨(u,v),fun j => l _ (mem_image_of_mem _ (mem_univ j)),a⟩

theorem above_open (J : Type*) [Fintype J] :
    IsOpen {Z : J → ℂ | ∀ i, 0 < (Z i).im} := by
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
    (Complex.continuous_im.comp (continuous_apply j))

theorem completion (u : S.card = 2*m-2) (v : Above S) (r : RealSection m S) :
    ∃ T, Strong m T := by
  let A := {Z : S → ℂ | ∀ i, 0 < (Z i).im} ∩ {Z : S → ℂ | Bad m Z}ᶜ
  have o : IsOpen A := (above_open S).inter (closed_bad m S).isOpen_compl
  have e : (fun i : S => i.val) ∈ A := by
    refine ⟨fun j => v _ j.property,(real_iff _).mp ?_⟩
    simpa using r
  obtain ⟨Z,g,b,w⟩ := general_dense.exists_mem_open o ⟨_,e⟩
  change General Z at g
  refine ⟨univ.image Z,?_,?_,(real_iff _).mpr w,fun _ _ => g.exclude⟩
  · rw [card_image_of_injective _ g.inj_points,card_univ,Fintype.card_coe,u]
  intro z d
  obtain ⟨j,_,rfl⟩ := mem_image.mp d
  exact b j

assert_kernel_only completion
end
end TetraStereo.Clar.Six.Frame
