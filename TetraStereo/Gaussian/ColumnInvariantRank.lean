import TetraStereo.Gaussian.ColumnInvariantInterpolation
import TetraStereo.Gaussian.ScalarArity

/-!
# Graviterra — arithmetic rank of independent columns

Project a contact onto any nonzero block. Free coordinates for that
projection remain free simultaneously on every block of the original
label. The actual rank-nullity rule then pays for all copies. Neither
the coefficient list nor the field extension needs a distinguished
first element.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarTerms ScalarTable
variable {V I J E : Type} [AddCommGroup V] [Field E]
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {f : E →+* AddMonoid.End V} {B : Subfield E}

theorem Free.rank [Fintype I] {P : Set (I → V)} {s : Finset I} (fr : Free P s)
    (T : Ranks H) (hp : H.alg.has P) : S.G.d P = (Fintype.card s : ℝ) := by
  have eq : select (Subtype.val : s → I) '' P = univ := eq_univ_of_forall fr.onto
  rw [select_rank T hp _ fr.det,eq,T.whole]

def contact (f : E →+* AddMonoid.End V) (a : I → E) (P : Set (I × J → V)) :=
  P ∩ range (col (J := J) f a)

def block (e : I) (j : J) : I × J := (e,j)

def restrict (s : Finset J) (p : I × s) : I × J := (p.1,p.2.val)

variable {a : I → E} {P : Set (I × J → V)}

theorem Stable.contact (h : Stable f P) (a : I → E) :
    Stable f (ColumnInvariant.contact f a P) := by
  rintro T ht _ ⟨hp,y,rfl⟩
  exact ⟨h _ ht _ hp,T ∘ y,funext fun p => (ht _ _).symm⟩

theorem injective_at (f : E →+* AddMonoid.End V) {u : E} (hu : u ≠ 0) :
    Injective (f u) := by
  apply LeftInverse.injective (g := f u⁻¹)
  intro x
  change (f u⁻¹ * f u) x = x
  rw [← map_mul,inv_mul_cancel₀ hu,map_one]
  rfl

theorem contact_rank [Fintype I] [Fintype J] (T : Ranks H)
    (hq : H.alg.has (contact f a P)) {e : I} (he : a e ≠ 0) :
    S.G.d (contact f a P) = S.G.d (select (block e) '' contact f a P) := by
  apply select_rank T hq
  rintro _ ⟨_,y,rfl⟩ hz
  have zero (j : J) : y j = 0 :=
    injective_at f he ((congrFun hz j).trans (f (a e)).map_zero.symm)
  funext p
  exact (congrArg (f _) (zero p.2)).trans (f _).map_zero

theorem columns {e : I} (he : a e ≠ 0) {s : Finset J}
    (onto : Onto (select (block e) '' contact f a P) s) (v : s → V) :
    col f a v ∈ select (restrict s) '' P := by
  obtain ⟨_,⟨_,⟨hp,y,rfl⟩,rfl⟩,eq⟩ := onto (fun j => f (a e) (v j))
  refine ⟨_,hp,funext fun p => ?_⟩
  have hv : y p.2.val = v p.2 := injective_at f he (congrFun eq p.2)
  exact congrArg (f (a p.1)) hv

theorem Stable.bound [Fintype I] [Fintype J] (stable : Stable (f.comp B.subtype) P)
    (T : Ranks H) (hp : H.alg.has P) (hi : LinearIndependent B a)
    (hq : H.alg.has (ColumnInvariant.contact f a P)) :
    (Fintype.card I : ℝ) * S.G.d (ColumnInvariant.contact f a P) ≤ S.G.d P := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    rw [Fintype.card_eq_zero,Nat.cast_zero,zero_mul]
    exact nonneg T hp
  | inr h =>
    obtain ⟨e⟩ := h
    have he := hi.ne_zero e
    have stable' := (stable.extend_field.contact a).select (block e)
    obtain ⟨s,fr⟩ := stable'.free (select_old hq _)
    have ht := select_has H.alg (restrict (I := I) s)
    have fill := (stable.select (restrict s)).full_of_columns (image_has ht hp) hi
      (columns he fr.onto)
    have cost := nullity T ht hp
    rw [fill,T.whole,Fintype.card_prod,Nat.cast_mul] at cost
    rw [contact_rank T hq he,fr.rank T (select_old hq _),cost]
    exact le_add_of_nonneg_right (nonneg T (part_has ht hp))

#print axioms Free.rank
#print axioms Stable.contact
#print axioms injective_at
#print axioms contact_rank
#print axioms columns
#print axioms Stable.bound

end Graviterra.ColumnInvariant
end
