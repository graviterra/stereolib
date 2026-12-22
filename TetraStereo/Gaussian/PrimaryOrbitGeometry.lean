import TetraStereo.Gaussian.PrimaryIncidence
import TetraStereo.Gaussian.PrimaryOrbitField

/-!
# Graviterra — constructing the residual independent-list evidence

Take the actual old label lattice on each tuple power, with literal
meets and joins and order continuity of its rank. Restriction to the
residual summand preserves old joins. The actual group of linear
symmetries preserves the two relevant subspaces. Only fixed labels need
coefficient rows. This constructs ListTest on every old label without
assuming either of its two numerical identities, its submodularity,
its list independence, or either of its continuity conditions.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open LinearMap Companion Minimum

variable {K V W F : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {A J : V →ₗ[K] W} {R : Ranks A J} {Z G : Submodule K V}
  {T : Module.End K V} {n : ℕ} {D : OrbitField T G F}

def contact (T : Module.End K V) (G : Submodule K V) (n : ℕ) := G.map (orbit T n)

theorem contact_eq (Y : Submodule K (Vec n V)) :
    Y ⊓ contact T G n = (Y.comap (orbit T n) ⊓ G).map (orbit T n) := by
  ext y
  constructor
  · rintro ⟨h,z,hz,rfl⟩
    exact ⟨z,⟨h,hz⟩,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨hz.1,z,hz.2,rfl⟩

theorem contact_read (Y : Submodule K (Vec n V)) :
    (Y ⊓ contact T G n).map (LinearMap.proj 0) = Y.comap (orbit T n) ⊓ G := by
  rw [contact_eq,← Submodule.map_comp]
  have e : (LinearMap.proj 0).comp (orbit T n) = LinearMap.id :=
    LinearMap.ext fun x => orbit_zero (n := n) T x
  rw [e,Submodule.map_id]

structure OrbitGeometry (R : Ranks A J) (D : OrbitField T G F) (n : ℕ) where
  L : Type*
  [lattice : CompleteLattice L]
  H : Type*
  I : Incidence (R.inputs n) L
  anchor : L → ℝ
  strict : StrictMono anchor
  cut : I.cuts (box G n)
  joint : I.cuts (contact T G n)
  split : ∀ x y, I.piece (box G n) (x ⊔ y) = I.piece (box G n) x ⊔ I.piece (box G n) y
  action : H → L ≃o L
  symm : H → Vec n V ≃ₗ[K] Vec n V
  maps : ∀ g x, I.old (action g x) = (I.old x).map (symm g).toLinearMap
  preserves : ∀ g Y, I.good Y → R.inputs n (Y.map (symm g).toLinearMap) = R.inputs n Y
  fixBox : ∀ g, (box G n).map (symm g).toLinearMap = box G n
  fixGraph : ∀ g, (contact T G n).map (symm g).toLinearMap = contact T G n
  project : ∀ Y, I.good Y → R.r (Y.map (LinearMap.proj 0)) ≤ R.inputs n Y
  orbit_le : ∀ U : Submodule K V, U ≤ G → I.good (U.map (orbit T n)) →
    R.inputs n (U.map (orbit T n)) ≤ R.r U
  width : ℕ
  fixed : ∀ x, (∀ g, action g x = x) → Mixture (D.coeff n) K (Fin width)
    (I.size (box G n) x) (I.size (contact T G n) x)

attribute [local instance] OrbitGeometry.lattice

namespace OrbitGeometry
variable (O : OrbitGeometry R D n)

def mixed : Mixed (D.coeff n) K (Fin O.width) O.action (O.I.size (box G n))
    (O.I.size (contact T G n)) where
  modular := O.I.exact _ O.cut O.split
  super := O.I.super _ O.joint
  contM := O.I.continuous _ O.cut
  contC := O.I.continuous _ O.joint
  nonneg := O.I.nonneg _
  upper := ⟨_,O.I.upper _⟩
  fixedM g := O.I.fixed _ O.cut _ (O.symm g) (O.maps g) (O.fixBox g) (O.preserves g)
  fixedC g := O.I.fixed _ O.joint _ (O.symm g) (O.maps g) (O.fixGraph g) (O.preserves g)
  coeff := O.fixed

theorem actual (x : O.L) :
    O.I.size (contact T G n) x = R.r ((O.I.old x).comap (orbit T n) ⊓ G) := by
  have h : O.I.good (O.I.old x ⊓ contact T G n) := O.joint x
  have e := O.project _ h
  rw [contact_read] at e
  apply le_antisymm _ e
  change R.inputs n (O.I.old x ⊓ contact T G n) ≤ _
  rw [contact_eq]
  rw [contact_eq] at h
  exact O.orbit_le _ inf_le_right h

def atLabel (x : O.L) : ListTest K n (R.inputs n (O.I.old x ⊓ box G n))
    (R.r ((O.I.old x).comap (orbit T n) ⊓ G)) where
  F := F
  a := D.coeff n
  indep := D.independent n
  arity := O.width
  L := O.L
  group := O.H
  action := O.action
  M := O.I.size (box G n)
  C := O.I.size (contact T G n)
  r := O.anchor
  strict := O.strict
  mix := O.mixed
  list := x
  old := rfl
  new := O.actual x

def lists (P : ∀ n, OrbitGeometry R D n)
    (old : ∀ n, ∃ x, (P n).I.old x = chainSpace A J Z n) (n : ℕ) :
    ListTest K n (R.inputs n (chainSpace A J Z n ⊓ box G n))
      (R.r ((chainSpace A J Z n).comap (orbit T n) ⊓ G)) :=
  (old n).choose_spec ▸ (P n).atLabel (old n).choose

end OrbitGeometry
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.OrbitGeometry.mixed
#print axioms Graviterra.Primary.Chain.OrbitGeometry.actual
#print axioms Graviterra.Primary.Chain.OrbitGeometry.atLabel
#print axioms Graviterra.Primary.Chain.OrbitGeometry.lists
