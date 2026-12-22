import TetraStereo.Gaussian.ColumnCompanionCenter
import TetraStereo.Gaussian.ColumnCompanionGenerators

/-!
# Graviterra — finite scalar extensions are order-detectable

The center of an extended diagram is precisely the adjoined field.
Inclusion between two such diagrams is equivalent to inclusion of their
coefficient subalgebras. Consequently equality of the diagrams recovers
the entire finite scalar extension.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function ScalarTerms ScalarTable ColumnInvariant
variable {V I J E : Type} [AddCommGroup V] [Module ℚ V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {K L : Subalgebra B E}
  {b : Module.Basis I B K} {c : Module.Basis J B L} [Fintype I] [Fintype J]

def Included (A D : Old V) : Prop :=
  ∀ {R : Type} [Fintype R] {X : Set (R → V)}, A.has X → D.has X

omit [Module ℚ V] in
theorem ranked_nontrivial (T : Ranks H) : Nontrivial V := by
  by_contra h
  letI := not_nontrivial_iff_subsingleton.mp h
  have eq : (univ : Set (Unit → V)) = {0} := by
    symm
    apply eq_univ_of_forall
    exact fun x => show x = 0 from Subsingleton.elim _ _
  have n := T.whole (I := Unit)
  rw [eq,T.empty,Fintype.card_unit,Nat.cast_one] at n
  exact zero_ne_one n

variable (C : Context H D f (entries b)) (hs : Simple D) (cen : Center D f B)
  (name : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (arith : ∀ z : E, H.alg.has (ScalarTerms.graph (f z)))
  (keep : ∀ z : E, Preserves D (f z))

include C hs cen name arith keep

theorem center_iff (T : V →+ V) :
    (finite D f K).has (ScalarTerms.graph T) ∧
      ColumnInvariant.Invariant (finite D f K) (ScalarTerms.graph T) ↔
      ∃ z : K, T = f z.val := by
  have ag : ∀ z : K, H.alg.has (ScalarTerms.graph (f z.val)) := fun z => arith _
  constructor
  · rintro ⟨hg,inv⟩
    exact necessary C hs cen name ag hg (graph_invariant.mp (original inv))
  rintro ⟨z,rfl⟩
  refine ⟨names z,graph_invariant.mpr ?_⟩
  exact fun _ ht x => (commutes (preserves C name ag (keep z.val)) ht x).symm

theorem inclusion (F : Context H D f (entries c)) :
    Included (finite D f K) (finite D f L) ↔ K ≤ L := by
  letI := ranked_nontrivial C.ranks
  constructor
  · intro h z hz
    exact (visible_iff F hs cen name (fun z => arith z.val) keep z).mp
      (h (names (K := K) ⟨z,hz⟩))
  intro h R _ X hx
  have inc : Included D (finite D f L) := fun {_} [_] {_} h => into h
  have fg (i : I) : (finite D f L).has (ScalarTerms.graph (f (entries b i))) :=
    names (K := L) (f := f) (D := D) ⟨entries b i,h (b i).property⟩
  exact least (A := finite D f L) C name (fun z => arith z.val) inc fg hx

theorem recovered (F : Context H D f (entries c)) :
    (Included (finite D f K) (finite D f L) ∧ Included (finite D f L) (finite D f K)) ↔
      K = L := by
  rw [inclusion C hs cen name arith keep F,inclusion F hs cen name arith keep C]
  exact le_antisymm_iff.symm

#print axioms ranked_nontrivial
#print axioms center_iff
#print axioms inclusion
#print axioms recovered

end Graviterra.ColumnCompanion
end
