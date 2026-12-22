import TetraStereo.Gaussian.ColumnInvariantEntry
import Mathlib.Algebra.Module.Hom
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Graviterra — coefficient equations and their linear symmetries

On a simple piece the old central maps supply actual coefficients
for a system of equations. Hence every endomorphism linear over that
coefficient field preserves the label. This gives a second source of
free coordinate projections, valid even outside the old diagram.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarTerms ScalarTable
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (I → V)} {s : Finset I} {f : E →+* AddMonoid.End V} {B : Subfield E}

def Rows (f : E →+* AddMonoid.End V) (P : Set (I → V)) (s : Finset I) : Prop :=
  ∃ b : I → s → E, ∀ x, x ∈ P ↔ ∀ i, x i = ∑ j : s, f (b i j) (x j.val)

def Stable (f : E →+* AddMonoid.End V) (P : Set (I → V)) : Prop :=
  ∀ T : V →+ V, (∀ a : E, Function.Commute T (f a)) → ∀ x ∈ P, T ∘ x ∈ P

theorem Invariant.describe [Fintype I] (inv : Invariant D P) (hd : InAmbient H D)
    (hs : Simple D) (cen : Center D f B) (hp : D.has P) :
    ∃ s, Free P s ∧ Rows (f.comp B.subtype) P s := by
  obtain ⟨s,fr⟩ := inv.free hd hp hs
  let L := fr.lift (hd hp)
  obtain ⟨b,hb⟩ := L.entries hp inv cen
  refine ⟨s,fr,b,fun x => ?_⟩
  let y := select (Subtype.val : s → I) x
  have rhs (i : I) : L.val y i = ∑ j : s, f.comp B.subtype (b i j) (x j.val) := hb y i
  constructor
  · exact fun hx i => (congrFun (L.inverse _ hx).symm i).trans (rhs i)
  intro h
  have eq : L.val y = x := funext fun i => (rhs i).trans (h i).symm
  exact eq ▸ L.mem y

theorem Rows.stable (h : Rows f P s) : Stable f P := by
  obtain ⟨b,hb⟩ := h
  intro T ht x hx
  apply (hb _).mpr
  intro i
  change T (x i) = _
  rw [(hb x).mp hx i,map_sum]
  exact Finset.sum_congr rfl fun j _ => ht (b i j) (x j.val)

theorem Stable.extend_field (h : Stable (f.comp B.subtype) P) : Stable f P :=
  fun T ht => h T (fun a => ht a.val)

theorem Stable.select (h : Stable f P) (p : J → I) :
    Stable f (ScalarTable.select p '' P) := by
  rintro T ht _ ⟨x,hx,rfl⟩
  exact ⟨T ∘ x,h _ ht x hx,rfl⟩

theorem Stable.extends_coords (h : Stable f P) : Extends P := by
  intro s i x hx hz ne v
  letI : Module E V := Module.compHom V f
  have hbot : x i ∉ (⊥ : Submodule E V) := ne
  obtain ⟨T,_,he⟩ := (0 : (⊥ : Submodule E V) →ₗ[E] V).exists_extend_of_notMem hbot v
  refine ⟨T ∘ x,h T.toAddMonoidHom (fun a u => T.map_smul a u) _ hx,?_,he⟩
  exact funext fun j => (congrArg T (congrFun hz j)).trans T.map_zero

theorem Stable.free [Fintype I] (h : Stable f P) (hp : H.alg.has P) :
    ∃ s, Free P s :=
  free_of_extends hp h.extends_coords

#print axioms Invariant.describe
#print axioms Rows.stable
#print axioms Stable.extend_field
#print axioms Stable.select
#print axioms Stable.extends_coords
#print axioms Stable.free

end Graviterra.ColumnInvariant
end
