import TetraStereo.Gaussian.ColumnCompanionLanguage
import TetraStereo.Gaussian.ColumnCompanionMetric

/-!
# Graviterra — the finite diagram has a single-column normal form

All finite terms over the extension reduce to one old predicate on
the basis column of the output tuple. Among old predicates giving the
same inverse image, the regular expansion is the unique one attaining
the degree-scaled rank. It is contained in every other such predicate.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function Module ScalarTerms ScalarTable ColumnInvariant
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (J → V)} {Q R : Set (I × J → V)}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {K : Subalgebra B E}
  {b : Basis I B K} [Fintype I] [Fintype J]

def finite (D : Old V) (f : E →+* AddMonoid.End V) (K : Subalgebra B E) : Old V where
  has {J} P := ∃ t : Term D K J, Term.actual (K := K) f t = P
  full := by
    intro J _
    exact ⟨.old _ (D.full (I := J)),rfl⟩
  cap := by
    rintro _ _ _ _ ⟨a,rfl⟩ ⟨c,rfl⟩
    exact ⟨.cap a c,rfl⟩
  sub := by
    rintro _ _ fin _ p _ ⟨a,rfl⟩
    exact ⟨.sub fin p a,rfl⟩
  drop := by
    rintro J _ _ ⟨a,rfl⟩
    refine ⟨.project (inferInstanceAs (Fintype (Option J))) (@some J) a,?_⟩
    rw [Term.actual]
    exact (drop_eq (Term.actual (K := K) f a)).symm
  diag := ⟨.old _ D.diag,rfl⟩

omit [Fintype J] in
theorem into (hp : D.has P) : (finite D f K).has P := ⟨.old _ hp,rfl⟩

theorem names (z : K) : (finite D f K).has (ScalarTerms.graph (f z.val)) := ⟨.scalar z,rfl⟩

theorem column_old (b : Basis I B K) :
    (finite D f K).has (plot (col (J := J) f (entries b))) := by
  let pos (p : I × J) : Bool → J ⊕ I × J := fun q => if q then .inr p else .inl p.2
  have h := (finite D f K).all
    (fun p => {u | u ∘ pos p ∈ ScalarTerms.graph (f (entries b p.1))})
    (fun p => (finite D f K).pull (pos p) (names (b p.1)))
  convert h using 1
  ext u
  change u ∘ Sum.inr = col f (entries b) (u ∘ Sum.inl) ↔ _
  rw [eq_comm,funext_iff]
  rfl

theorem preimage_old (b : Basis I B K) (hq : D.has Q) :
    (finite D f K).has (col f (entries b) ⁻¹' Q) :=
  ScalarMatrixRules.map_preimage (column_old b) (into hq)

variable [Module ℚ V] (C : Context H D f (entries b))
include C

theorem Match.least (a : Match H D f (entries b) P Q) (hr : D.has R)
    (send : ∀ x ∈ P, col f (entries b) x ∈ R) : Q ⊆ R := by
  have sub : Q ∩ R ⊆ Q := inter_subset_left
  have mem : D.has (Q ∩ R) := D.cap a.large hr
  have lo := C.lower a.small mem (fun x hx => ⟨a.sends x hx,send x hx⟩)
  rw [a.rank] at lo
  have eq : Q ∩ R = Q := by
    by_contra ne
    exact (C.ranks.strict (C.inside mem) (C.inside a.large) sub ne).not_ge lo
  exact fun x hx => (show x ∈ Q ∩ R by rw [eq]; exact hx).2

variable (name : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (arith : ∀ z : K, H.alg.has (ScalarTerms.graph (f z.val)))

include name arith

theorem finite_iff : (finite D f K).has P ↔ ∃! Q, Match H D f (entries b) P Q := by
  constructor
  · rintro ⟨t,rfl⟩
    have h := t.matching C name arith
    exact ⟨_,h,fun _ m => m.unique C h⟩
  rintro ⟨Q,h,_⟩
  rw [h.recover C]
  exact preimage_old b h.large

theorem normal_form : (finite D f K).has P ↔
    ∃ Q, D.has Q ∧ P = col f (entries b) ⁻¹' Q := by
  constructor
  · intro h
    obtain ⟨Q,m,_⟩ := (finite_iff C name arith).mp h
    exact ⟨_,m.large,m.recover C⟩
  rintro ⟨_,hq,rfl⟩
  exact preimage_old b hq

#print axioms finite
#print axioms column_old
#print axioms preimage_old
#print axioms Match.least
#print axioms finite_iff
#print axioms normal_form

end Graviterra.ColumnCompanion
end
