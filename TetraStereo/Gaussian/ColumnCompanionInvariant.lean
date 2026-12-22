import TetraStereo.Gaussian.ColumnCompanionFinite

/-!
# Graviterra — simplicity survives a finite scalar extension

The least old expansion inherits invariance. In particular its
coefficient equations are still over the original field. On a unary
relation, a nonzero input produces an independent basis column.
Interpolation transports this column to every other input.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function Module ScalarTerms ScalarTable ColumnInvariant
variable {V I J E : Type} [AddCommGroup V] [Module ℚ V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (J → V)} {Q : Set (I × J → V)}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {K : Subalgebra B E}
  {b : Basis I B K} [Fintype I] [Fintype J]

omit [Module ℚ V] [Fintype J] in
theorem original (inv : ColumnInvariant.Invariant (finite D f K) P) :
    ColumnInvariant.Invariant D P :=
  fun T ht => inv T (into ht)

variable (C : Context H D f (entries b))
include C

theorem Match.invariant (m : Match H D f (entries b) P Q)
    (inv : ColumnInvariant.Invariant D P) : ColumnInvariant.Invariant D Q := by
  intro T ht x hx
  have old := ScalarMatrixRules.map_preimage (act_has ht) m.large
  have send : ∀ y ∈ P, col f (entries b) y ∈ (act T (I × J)) ⁻¹' Q := by
    intro y hy
    have eq : act T (I × J) (col f (entries b) y) = col f (entries b) (T ∘ y) :=
      funext fun p => commutes (C.keep p.1) ht (y p.2)
    rw [mem_preimage,eq]
    exact m.sends _ (inv _ ht _ hy)
  exact m.least C old send hx

variable (hs : Simple D) (cen : Center D f B)
include hs cen

theorem Match.stable (m : Match H D f (entries b) P Q)
    (inv : ColumnInvariant.Invariant D P) :
    ColumnInvariant.Stable (f.comp B.subtype) Q := by
  obtain ⟨_,_,rows⟩ := (m.invariant C inv).describe C.inside hs cen m.large
  exact rows.stable

theorem unary {A : Set (Unit → V)} {W : Set (I × Unit → V)}
    (m : Match H D f (entries b) A W) (inv : ColumnInvariant.Invariant D A) :
    A = {0} ∨ A = univ := by
  by_cases hz : A = {0}
  · exact Or.inl hz
  obtain ⟨v,hv,ne⟩ : ∃ v ∈ A, v () ≠ 0 := by
    by_contra! bad
    apply hz
    exact Subset.antisymm (fun x hx => show x = 0 from funext fun _ => bad x hx)
      (singleton_subset_iff.mpr (H.zero m.small))
  right
  apply eq_univ_of_forall
  intro y
  obtain ⟨T,hT,he⟩ := interpolate f (independent b) ne (fun i => f (entries b i) (y ()))
  have mem := m.stable C hs cen inv T hT _ (m.sends v hv)
  have eq : T ∘ col f (entries b) v = col f (entries b) y := funext fun p => he p.1
  rw [m.recover C,mem_preimage,← eq]
  exact mem

theorem simple (name : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
    (arith : ∀ z : K, H.alg.has (ScalarTerms.graph (f z.val))) : Simple (finite D f K) := by
  intro A ha inv
  obtain ⟨_,m,_⟩ := (finite_iff C name arith).mp ha
  exact unary C hs cen m (original inv)

#print axioms original
#print axioms Match.invariant
#print axioms Match.stable
#print axioms unary
#print axioms simple

end Graviterra.ColumnCompanion
end
