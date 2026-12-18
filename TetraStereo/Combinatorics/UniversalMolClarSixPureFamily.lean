import TetraStereo.Combinatorics.UniversalMolClarSixPureClosest
import TetraStereo.Combinatorics.UniversalMolClarSixPureCriterion

/-! # If no binary subdivision works, only the star can vary -/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Six.Pure Six.Phases Matching MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section

abbrev Coeff50 := Coeff G.edge

def Family (a : Coeff50) (F : Set Coeff50) := ∀ f ∈ F, EqualZ a f

variable {a f g : Coeff50} {F T : Set Coeff50} {p q : Drawing50}

theorem Family.sub (h : Family a F) (s : T ⊆ F) : Family a T := fun b m => h b (s m)

theorem Family.lengths (h : Family a F) : Lengths a F :=
  fun b m => EqualZ.lengths Patch50.chart (h b m).flip

theorem Family.movements (h : Family a F) (x : f ∈ F) (y : g ∈ F) :
    ∃ c, coupling f - coupling g = flux graph c := by
  apply signed
  intro z
  rw [Stripe.subtract,←Matching.expand,←Matching.expand,map_sub,atZ,atZ,((h _ x).flip.link (h _ y)),
    sub_self]

theorem Family.minimum (h : Family a F) (e : ¬Splits F) (s : Closest F p q) :
    ∃ v, duo p q = graph 5 v := by
  obtain ⟨f,x,g,y,t⟩ := s.moving h.lengths e
  obtain ⟨c,k⟩ := h.movements x y
  have z : flux graph c (duo p q) ≠ 0 := by rw [←k,Pi.sub_apply];exact sub_ne_zero.mpr t
  obtain ⟨j,w,i,v,d,m,u,n⟩ := cluster separated z
  rw [←k,Pi.sub_apply,sub_ne_zero] at n
  obtain ⟨r,b,l,o⟩ := moving_edge x y n
  rw [←d] at u
  have v := exception d.symm l m u (s.impossible h.lengths o)
  exact ⟨w,v ▸ d.symm⟩

theorem Family.only (h : Family a F) (e : ¬Splits F) (n : ¬Linked F p q) :
    (p = P ∧ (q = Q ∨ q = R)) ∨ ((p = Q ∨ p = R) ∧ q = P) := by
  obtain ⟨x,y,s⟩ := closest n
  obtain ⟨v,t⟩ := h.minimum e s
  have l : distance x y = Fintype.card Idx := by
    rcases exceptional t with ⟨rfl,rfl|rfl⟩|⟨rfl|rfl,rfl⟩
    · exact full true
    · exact full false
    · rw [distance_comm];exact full true
    rw [distance_comm];exact full false
  have r : Closest F p q :=
    ⟨n,fun _ _ k => s.near _ _ (l.symm ▸ k.trans_le (Six.Pure.upper p q))⟩
  obtain ⟨_,w⟩ := h.minimum e r
  exact exceptional w

theorem Family.branch (h : Family a F) (e : ¬Splits F) : Linked F Q R := by
  by_contra n
  rcases h.only e n with l|l
  · exact pq l.1.symm
  exact pr l.2.symm

theorem Family.no_others (h : Family a F) (e : ¬Splits F) (t : Drawing50)
    (p : t ≠ P) (q : t ≠ Q) (r : t ≠ R) : a t = 0 := by
  by_contra u
  have k (x) : Linked F x t := by
    by_contra n
    rcases h.only e n with ⟨_,v|v⟩|⟨_,v⟩
    · exact q v
    · exact r v
    exact p v
  exact e (.inl fun x y => h.lengths.join u (k x) (k y).swap)

assert_kernel_only Family.only
assert_kernel_only Family.no_others
end
end TetraStereo.Clar.Patch50.Rigidity
