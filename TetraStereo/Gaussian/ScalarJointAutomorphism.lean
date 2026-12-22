import TetraStereo.Gaussian.ScalarJointComplete
import TetraStereo.Gaussian.HatDouble

/-!
# Graviterra — an involution of the least completed joint diagram

There is one change of coordinates on the original space. It exchanges
both operators and every paired limit on that space, inducing a rank
isometry on all arities of the closed diagram with both graphs.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarPairs ScalarTable ScalarExchange Hat Cardinal
open scoped Cardinal
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {F : Bool → Space S → Space S} {g : Space S ≃ₗ[ℚ] Space S}

def translate (g : Space S ≃ₗ[ℚ] Space S) {I : Type} (X : Set (I → Space S)) :=
  (fun v => g ∘ v) '' X

/-- A symmetry is required to act on actual vectors, to keep each old
label, and to be rank-preserving on the enlarged completed diagram. -/
structure Motion (D : Old (Space S)) (F : Bool → Space S → Space S)
    (g : Space S ≃ₗ[ℚ] Space S) : Prop where
  twice : Involutive g
  exchange : ∀ b x, g (F b x) = F (!b) (g x)
  fixed : ∀ {I : Type} [Fintype I] {X : Set (I → Space S)}, D.has X → translate g X = X
  closed : ∀ {I : Type} [Fintype I] {X : Set (I → Space S)}, Full (ambient S) D F X →
    Full (ambient S) D F (translate g X)
  rank : ∀ {I : Type} [Fintype I] {X : Set (I → Space S)}, Full (ambient S) D F X →
    Hat.rank (translate g X) = Hat.rank X

variable (h : Facts (ambient S) D F)

include h

theorem involution (l : WithLinear D ℚ) :
    ∃ g : Space S ≃ₗ[ℚ] Space S, Involutive g ∧ Implements ℚ (ambient S) D F g := by
  obtain ⟨j,hj⟩ := implement (ranks S) h ℚ l aleph0_lt_continuum (space_sum S)
  obtain ⟨a,ha⟩ := Hat.double S
  let g := a.trans ((swapWith j).trans a.symm)
  have e (x) : a (g x) = swapWith j (a x) := a.apply_symm_apply _
  refine ⟨g,?_,?_⟩
  · intro x
    apply a.injective
    rw [e,e,twice]
  intro I _ P hp v
  have eq : a ∘ (g ∘ v) = swapWith j ∘ (a ∘ v) := funext fun _ => e _
  rw [ha (hp.has false),ha (hp.has true),eq]
  exact hj.doubled hp _

theorem motion_of_implements (hi : Involutive g)
    (hg : Implements ℚ (ambient S) D F g) : Motion D F g := by
  refine ⟨hi,?_,?_,?_,?_⟩
  · intro b x
    cases b
    · exact ((hg (basic h (graphs D F).1) (ScalarLift.pair x (F false x))).mp rfl).symm
    exact ((hg (basic h (graphs D F).2) (ScalarLift.pair x (F true x))).mp rfl).symm
  · intro I _ X hx
    exact hg.setwise (basic h (old D F hx)) false
  · intro I _ X hx
    obtain ⟨P,hp,rfl⟩ := (full_iff h).mp hx
    rw [translate,hg.setwise hp false]
    exact hp.full _
  intro I _ X hx
  obtain ⟨P,hp,rfl⟩ := (full_iff h).mp hx
  rw [translate,hg.setwise hp false]
  exact hp.rank (ranks S) h true false

theorem exists_motion (l : WithLinear D ℚ) :
    ∃ g : Space S ≃ₗ[ℚ] Space S, Motion D F g ∧ Implements ℚ (ambient S) D F g := by
  obtain ⟨g,hi,hg⟩ := involution h l
  exact ⟨g,motion_of_implements h hi hg,hg⟩

variable {I : Type} [Fintype I] {X Y : Set (I → Space S)}

theorem Motion.isometry (hg : Motion D F g) (hx : Full (ambient S) D F X)
    (hy : Full (ambient S) D F Y) :
    gap (translate g X) (translate g Y) = gap X Y := by
  have hcap : Full (ambient S) D F (X ∩ Y) :=
    (complete (ranks S) h.old h.graphs).cap hx hy
  have inj : Injective (fun v : I → Space S => g ∘ v) :=
    fun _ _ e => funext fun i => g.injective (congrFun e i)
  have he : translate g X ∩ translate g Y = translate g (X ∩ Y) :=
    (Set.image_inter inj).symm
  unfold gap
  rw [he,hg.rank hx,hg.rank hy,hg.rank hcap]

#print axioms involution
#print axioms motion_of_implements
#print axioms exists_motion
#print axioms Motion.isometry

end Graviterra.ScalarJoint
end
