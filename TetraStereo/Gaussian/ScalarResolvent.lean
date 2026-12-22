import TetraStereo.Gaussian.ScalarFullRank

/-!
# Graviterra — the uniform resolvent of an infinite orbit

The comparison can be a relation with zero vertical kernel. It need
only be invariant under the orbit maps and the conjugators. This covers
every total operator with an old graph, as well as every operator
central in the larger arithmetic table.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Function ScalarTerms ScalarMeets
variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {P : Set (Bool → V)} {Y : V → V}

def Invariant (H : Ambient S) (D : Old V) (P : Set (Bool → V)) : Prop :=
  ∀ Z : V →+ V, H.alg.has (ScalarTerms.graph Z) → Preserves D Z → ∀ v ∈ P, Z ∘ v ∈ P

def Central (H : Ambient S) (Y : V → V) : Prop :=
  H.alg.has (ScalarTerms.graph Y) ∧
    ∀ Z : V → V, H.alg.has (ScalarTerms.graph Z) → ∀ x, Y (Z x) = Z (Y x)

variable (M : Setup H D C q U)
include M

theorem Setup.disjoint (hp : H.alg.has P) (v : verticalZero P)
    (st : Invariant H D P) : P ∩ ScalarTerms.graph (U 0) = {0} := by
  have h : Stable (mix C q U) P := by
    rintro (i|i)
    · exact st _ (M.ordinary.has (q i)) (M.keepC (q i))
    exact st _ (M.joint.has (.inr i)) (M.keepU i)
  apply no_agreement M.ranks M.joint hp h v Sum.inr Sum.inr_injective (.inr 0)
  intro i
  obtain ⟨L,hl,fixed,hu,_⟩ := M.orbit i
  exact move_agreement M.ranks hl hp (st L.toAddMonoidHom hl fixed)
    (M.joint.has (.inr 0)) hu

theorem Setup.old_disjoint (hp : D.has P) (v : verticalZero P) :
    P ∩ ScalarTerms.graph (U 0) = {0} :=
  M.disjoint (M.old hp) v (fun _ _ h => h hp)

theorem Setup.old_gap (h : D.has (ScalarTerms.graph Y)) :
    Gap S Y (U 0) :=
  full_gap M.ranks (M.old h) (M.joint.has (.inr 0))
    (M.old_disjoint h (graph_vertical (M.old h)))

theorem Setup.central_gap (h : Central H Y) : Gap S Y (U 0) := by
  apply full_gap M.ranks h.1 (M.joint.has (.inr 0))
  apply M.disjoint h.1 (graph_vertical h.1)
  intro Z hz _ v hv
  exact (h.2 _ hz _).trans (congrArg Z hv)

theorem Setup.scalar_gap (c : E) : Gap S (C c) (U 0) := by
  apply full_gap M.ranks (M.ordinary.has c) (M.joint.has (.inr 0))
  have st : Stable (mix C q U) (ScalarTerms.graph (C c)) := by
    rintro (i|i) v hv
    · exact (M.ordinary.commute c (q i) _).trans (congrArg (C (q i)) hv)
    exact (M.commute c i _).trans (congrArg (U i) hv)
  apply no_agreement M.ranks M.joint (M.ordinary.has c) st (graph_vertical (M.ordinary.has c))
    Sum.inr Sum.inr_injective (.inr 0)
  intro i
  obtain ⟨L,hl,_,hu,hc⟩ := M.orbit i
  exact move_agreement M.ranks hl (M.ordinary.has c)
    (fun _ h => (hc c _).symm.trans (congrArg L h)) (M.joint.has (.inr 0)) hu

#print axioms Setup.disjoint
#print axioms Setup.old_gap
#print axioms Setup.central_gap
#print axioms Setup.scalar_gap

end Graviterra.ScalarTable
end
