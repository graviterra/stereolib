import TetraStereo.Gaussian.ColumnCompanionCopies
import TetraStereo.Gaussian.ColumnInvariantClassification

/-!
# Graviterra — the finite-extension comparison principle

Given the contact estimate, it suffices to send the scalar column of
a predicate into the repeated predicate to obtain one inequality.
Equality is then a property of pairs of predicates in two arities.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Set Function ScalarTerms ScalarTable ColumnInvariant
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (J → V)} {Q : Set (I × J → V)}
  {f : E →+* AddMonoid.End V} {e : I → E} [Fintype I] [Fintype J]

def Bound (S : ScalarMeets.Space V κ) (D : Old V) (f : E →+* AddMonoid.End V)
    (e : I → E) : Prop :=
  ∀ {J : Type} [Fintype J] {Q : Set (I × J → V)}, D.has Q →
    (Fintype.card I : ℝ) * S.G.d (contact f e Q) ≤ S.G.d Q

theorem col_graph (hg : ∀ i, H.alg.has (ScalarTerms.graph (f (e i)))) :
    H.alg.has (plot (col (J := J) f e)) := by
  let pos (p : I × J) : Bool → J ⊕ I × J := fun b => if b then .inr p else .inl p.2
  have h := H.alg.all (fun p => {u | u ∘ pos p ∈ ScalarTerms.graph (f (e p.1))})
    (fun p => H.alg.pull (pos p) (hg p.1))
  convert h using 1
  ext u
  change u ∘ Sum.inr = col f e (u ∘ Sum.inl) ↔ _
  rw [eq_comm,funext_iff]
  rfl

theorem col_range (hg : ∀ i, H.alg.has (ScalarTerms.graph (f (e i)))) :
    H.alg.has (range (col (J := J) f e)) := by
  rw [← image_univ]
  exact image_has (col_graph hg) H.alg.full

theorem col_rank (T : Ranks H) (hg : ∀ i, H.alg.has (ScalarTerms.graph (f (e i))))
    (point : ∃ i, e i ≠ 0) (hp : H.alg.has P) :
    S.G.d (col f e '' P) = S.G.d P := by
  obtain ⟨i,hi⟩ := point
  have eq : part (col f e) P = {0} := by
    ext v
    constructor
    · intro h
      exact funext fun j =>
        injective_at f hi ((congrFun h.2 (i,j)).trans (f (e i)).map_zero.symm)
    intro hz
    rw [mem_singleton_iff] at hz
    subst v
    exact ⟨H.zero hp,funext fun p => (f (e p.1)).map_zero⟩
  have h := nullity T (col_graph hg) hp
  rw [eq,T.empty,add_zero] at h
  exact h.symm

structure Match (H : Ambient S) (D : Old V) (f : E →+* AddMonoid.End V)
    (e : I → E) (P : Set (J → V)) (Q : Set (I × J → V)) : Prop where
  small : H.alg.has P
  large : D.has Q
  sends : ∀ x ∈ P, col f e x ∈ Q
  rank : (Fintype.card I : ℝ) * S.G.d P = S.G.d Q

variable [Module ℚ V]

structure Context (H : Ambient S) (D : Old V) (f : E →+* AddMonoid.End V)
    (e : I → E) : Prop where
  ranks : Ranks H
  inside : InAmbient H D
  linear : WithLinear D ℚ
  graph : ∀ i, H.alg.has (ScalarTerms.graph (f (e i)))
  point : ∃ i, e i ≠ 0
  keep : ∀ i, Preserves D (f (e i))
  bound : Bound S D f e

variable (C : Context H D f e)
include C

theorem Context.lower (hp : H.alg.has P) (hq : D.has Q) (send : ∀ x ∈ P, col f e x ∈ Q) :
    (Fintype.card I : ℝ) * S.G.d P ≤ S.G.d Q := by
  have sub : col f e '' P ⊆ contact f e Q :=
    image_subset_iff.mpr fun x hx => ⟨send x hx,mem_range_self _⟩
  have le := mono C.ranks (image_has (col_graph C.graph) hp)
    (H.alg.cap (C.inside hq) (col_range C.graph)) sub
  rw [col_rank C.ranks C.graph C.point hp] at le
  exact (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (Fintype.card I : ℝ))).trans (C.bound hq)

theorem Context.old (hp : D.has P) : Match H D f e P (copies I P) :=
  ⟨C.inside hp,copies_old hp,fun x hx i => C.keep i hp x hx,
    (copies_rank C.ranks (C.inside hp) I).symm⟩

#print axioms col_graph
#print axioms col_range
#print axioms col_rank
#print axioms Context.lower
#print axioms Context.old

end Graviterra.ColumnCompanion
end
