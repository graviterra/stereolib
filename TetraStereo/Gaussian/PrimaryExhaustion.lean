import TetraStereo.Gaussian.PrimaryGeneric
import TetraStereo.Gaussian.PrimaryAssembly

/-!
# Graviterra — assembling a pencil without assuming the residual rank

Here the generic summand is an actual restricted pencil. Finite primary
summands need only the nilpotent compression calculation, ordinary
additivity on direct sums and rank-nullity on the corresponding unions.
The global estimate uses the rank of the omitted domain. A completely
generic law is allowed with no change of assumptions.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open LinearMap Finset
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {A J : V →ₗ[K] W} {Z G : Submodule K V}
  {T : Module.End K V} {R : Ranks A J} {D : Law ι} {f : ι → ℕ → ℝ}

def absorb (L : Submodule K V) (P : ι → ℕ → Submodule K V) (s : Finset ι) (h : ℕ) :=
  L ⊔ s.sup (fun p => P p h)

structure Exhaustion (R : Ranks A J) (Z G : Submodule K V) (T : Module.End K V)
    (D : Law ι) (f : ι → ℕ → ℝ) where
  generic : Residual R Z G T D.weights.generic
  part : ∀ p h, Compression (D.primary p) h (f p)
  pieces : ι → ℕ → Submodule K V
  inside : ∀ p h, pieces p h ≤ Z
  input : ∀ p h, R.r (pieces p h) = R.r Z * (D.primary p).w (h+1)
  output : ∀ p h, R.u ((pieces p h).map (tested A J T)) = (part p h).value
  nonneg : ∀ p i, 0 ≤ f p i
  bound : ∀ p i, f p i ≤ R.r Z
  total : R.r Z = R.r (roots A J T Z) + R.u (Z.map (tested A J T))
  restricted : ∀ s h,
    let L := absorb (Z ⊓ G) pieces s h
    R.r L = R.r (roots A J T L) + R.u (L.map (tested A J T))
  add_r : ∀ s h p, p ∉ s →
    let L := absorb (Z ⊓ G) pieces s h
    R.r (L ⊔ pieces p h) = R.r L + R.r (pieces p h)
  add_u : ∀ s h p, p ∉ s →
    let L := absorb (Z ⊓ G) pieces s h
    let P := tested A J T
    R.u (L.map P ⊔ (pieces p h).map P) = R.u (L.map P) + R.u ((pieces p h).map P)

namespace Exhaustion
variable (C : Exhaustion R Z G T D f)

theorem inside_union (s : Finset ι) (h : ℕ) :
    absorb (Z ⊓ G) C.pieces s h ≤ Z :=
  sup_le inf_le_left (Finset.sup_le (fun p _ => C.inside p h))

theorem finite_size (s : Finset ι) (h : ℕ) :
    R.r (absorb (Z ⊓ G) C.pieces s h) =
      R.r Z * (D.weights.generic + ∑ p ∈ s, (D.primary p).w (h+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [absorb,Finset.sup_empty,sup_bot_eq,sum_empty,add_zero]
    exact (C.generic.restrict_r C.generic.ok).trans (mul_comm ..)
  | @insert p s hp ih =>
    have e : absorb (Z ⊓ G) C.pieces (insert p s) h =
        absorb (Z ⊓ G) C.pieces s h ⊔ C.pieces p h := by
      rw [absorb,absorb,Finset.sup_insert,sup_comm (C.pieces p h),sup_assoc]
    rw [e,C.add_r s h p hp,ih,C.input,sum_insert hp]
    ring

theorem finite_image (s : Finset ι) (h : ℕ) :
    R.u ((absorb (Z ⊓ G) C.pieces s h).map (tested A J T)) =
      D.weights.generic * (R.r Z - R.generic Z) + ∑ p ∈ s, (C.part p h).value := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [absorb,Finset.sup_empty,sup_bot_eq,sum_empty,add_zero]
    exact C.generic.image_rank
  | @insert p s hp ih =>
    have e : absorb (Z ⊓ G) C.pieces (insert p s) h =
        absorb (Z ⊓ G) C.pieces s h ⊔ C.pieces p h := by
      rw [absorb,absorb,Finset.sup_insert,sup_comm (C.pieces p h),sup_assoc]
    rw [e,Submodule.map_sup,C.add_u s h p hp,ih,C.output,sum_insert hp]
    ring

def system : D.System (R.r Z - R.generic Z) f where
  rank := R.u (Z.map (tested A J T))
  arity := R.r Z
  nonneg := C.nonneg
  bound := C.bound
  part := C.part
  bounds s h := by
    have le := C.inside_union s h
    have k := R.mono_r (show roots A J T (absorb (Z ⊓ G) C.pieces s h) ≤
      roots A J T Z from inf_le_inf_right _ le)
    have img := R.mono_u (Submodule.map_mono (f := tested A J T) le)
    rw [C.finite_image] at img
    refine ⟨img,?_⟩
    have e := C.restricted s h
    dsimp only at e
    rw [C.finite_size,C.finite_image] at e
    linarith only [C.total,e,k]

include C
theorem rank_eq : R.u (Z.map (tested A J T)) =
    D.mean (R.r Z - R.generic Z) f := C.system.rank_eq

theorem same {V' W' : Type*} [AddCommGroup V'] [Module K V']
    [AddCommGroup W'] [Module K W'] {A' J' : V' →ₗ[K] W'} {Z' G' : Submodule K V'}
    {T' : Module.End K V'} {R' : Ranks A' J'} {D' : Law ι}
    (C' : Exhaustion R' Z' G' T' D' f)
    (old : R.r Z - R.generic Z = R'.r Z' - R'.generic Z')
    (kernels : ∀ p k, (D.primary p).w k = (D'.primary p).w k) :
    R.u (Z.map (tested A J T)) = R'.u (Z'.map (tested A' J' T')) := by
  rw [C.rank_eq,C'.rank_eq,old,Law.ext_w kernels]

end Exhaustion
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.Exhaustion.finite_image
#print axioms Graviterra.Primary.Chain.Exhaustion.rank_eq
#print axioms Graviterra.Primary.Chain.Exhaustion.same
