import TetraStereo.Gaussian.ScalarLocalField
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Graviterra — finite extensions are detected on enlarged tuples

Take finitely many generators of an algebra as a vector space. Apply each
generator to the original tuple. An old endomorphism killing this enlarged
tuple modulo Z kills the entire algebra orbit there, including every product.
-/

noncomputable section
namespace Graviterra.ScalarLocal

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} [Module ℚ (Space S)] {J : Type} [Fintype J]
  {D : Old (Space S)} {v : J → Space S} {Z : Set (J → Space S)}
  {E : Type} [Field E] {f : E →+* AddMonoid.End (Space S)}
  (H : Context D f) (hz : D.has Z)

def annihilator (v : J → Space S) {T : Module.End ℚ (Space S)}
    (ht : EndPreserves D T) : Submodule (field H hz v) E where
  carrier := {b | T ∘ (f b ∘ v) ∈ Z}
  zero_mem' := zero_mem H hz T v
  add_mem' := fun ha hb => add_mem H hz ha hb
  smul_mem' := by
    intro a b hb
    rw [Algebra.smul_def]
    exact mul_mem H ht (a := a.val) (b := b) a.property hb

def product (Z : Set (J → Space S)) (L : Type) : Set (L × J → Space S) :=
  {x | ∀ t : L, (fun j => x (t,j)) ∈ Z}

omit [Module ℚ (Space S)] in
theorem product_old (hz : D.has Z) (L : Type) [Fintype L] :
    D.has (product Z L) :=
  D.all _ (fun t => D.pull (fun j => (t,j)) hz)

include H hz

theorem enlarge (hv : v ∉ Z) (A : Subalgebra (field H hz v) E)
    (h : A.toSubmodule.FG) :
    ∃ (L : Type) (_ : Fintype L) (P : Set (L → Space S)) (hp : D.has P)
      (w : L → Space S), w ∉ P ∧ ∀ a ∈ A, a ∈ field H hp w := by
  classical
  obtain ⟨s,hs⟩ := h
  let w := fun p : ↥s × J => f p.1.val (v p.2)
  let P := product Z ↥s
  have hp : D.has P := product_old hz _
  have all (T : Module.End ℚ (Space S)) (ht : EndPreserves D T)
      (hw : T ∘ w ∈ P) : A.toSubmodule ≤ annihilator H hz v ht := by
    rw [← hs,Submodule.span_le]
    exact fun b hb => hw ⟨b,hb⟩
  refine ⟨_,inferInstance,P,hp,w,?_,?_⟩
  · intro hw
    have hi : EndPreserves D (LinearMap.id : Module.End ℚ (Space S)) :=
      fun {_} [_] {_} _ _ h => h
    have ho : LinearMap.id ∘ (f 1 ∘ v) ∈ Z := all _ hi hw A.one_mem
    rw [map_one] at ho
    exact hv ho
  intro a ha T ht hw t
  have hs' : t.val ∈ A := by
    change t.val ∈ A.toSubmodule
    rw [← hs]
    exact Submodule.subset_span t.property
  have h' : T ∘ (f (a*t.val) ∘ v) ∈ Z := all T ht hw (A.mul_mem ha hs')
  rw [map_mul] at h'
  exact h'

theorem algebraic_prediction (hv : v ∉ Z) {a : E} (ha : IsAlgebraic (field H hz v) a) :
    ∃ (L : Type) (_ : Fintype L) (P : Set (L → Space S)) (_ : D.has P)
      (w : L → Space S), w ∉ P ∧ Predicts D P w (f a) := by
  obtain ⟨L,hl,P,hp,w,hw,h⟩ :=
    enlarge H hz hv _ (isAlgebraic_iff_isIntegral.mp ha).fg_adjoin_singleton
  exact ⟨L,hl,P,hp,w,hw,h a (Algebra.subset_adjoin rfl)⟩

theorem avoids_transcendental (hv : v ∉ Z) {a : E} (ha : Avoids D (f a)) :
    Transcendental (field H hz v) a := by
  intro alg
  obtain ⟨L,hl,P,hp,w,hw,h⟩ := algebraic_prediction H hz hv alg
  exact hw (vanishes H.inside H.linear H.closed hp ha h)

#print axioms annihilator
#print axioms enlarge
#print axioms algebraic_prediction
#print axioms avoids_transcendental

end Graviterra.ScalarLocal
end
