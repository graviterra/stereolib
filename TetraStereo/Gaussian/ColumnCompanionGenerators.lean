import TetraStereo.Gaussian.ColumnCompanionFinite

/-!
# Graviterra — generators and preservers of the extension

Any old language containing the basis graphs already contains every
finite predicate over the extension. The original field action preserves
all these new predicates by the single-column description.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Function ScalarTerms ScalarTable ColumnInvariant
variable {V I J E : Type} [AddCommGroup V] [Field E] {D A : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (J → V)}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {K : Subalgebra B E}
  {b : Module.Basis I B K} [Fintype I] [Fintype J]

theorem finite_linear [Module ℚ V] (lin : WithLinear D ℚ) : WithLinear (finite D f K) ℚ :=
  ⟨fun q => into (lin.scalar q),into lin.sum⟩

theorem basis_graphs (e : I → E) (graphs : ∀ i, A.has (ScalarTerms.graph (f (e i)))) :
    A.has (plot (col (J := J) f e)) := by
  let pos (p : I × J) : Bool → J ⊕ I × J := fun q => if q then .inr p else .inl p.2
  have he : plot (col (J := J) f e) =
      {u | ∀ p : I × J, u ∘ pos p ∈ ScalarTerms.graph (f (e p.1))} := by
    ext u
    change u ∘ Sum.inr = col f e (u ∘ Sum.inl) ↔ _
    rw [eq_comm,funext_iff]
    rfl
  rw [he]
  refine A.all (fun p : I × J => {u | u ∘ pos p ∈ ScalarTerms.graph (f (e p.1))}) ?_
  intro p
  exact A.pull (P := ScalarTerms.graph (f (e p.1))) (pos p) (graphs p.1)

variable [Module ℚ V] (C : Context H D f (entries b))
  (name : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (arith : ∀ z : K, H.alg.has (ScalarTerms.graph (f z.val)))
include C name arith

theorem finite_inside : InAmbient H (finite D f K) := by
  intro L _ X hx
  obtain ⟨_,m,_⟩ := (finite_iff C name arith).mp hx
  exact m.small

theorem least
    (inc : ∀ {L : Type} [Fintype L] {X : Set (L → V)}, D.has X → A.has X)
    (graphs : ∀ i, A.has (ScalarTerms.graph (f (entries b i)))) (hp : (finite D f K).has P) :
    A.has P := by
  obtain ⟨Q,hq,h⟩ := (normal_form C name arith).mp hp
  rw [h]
  exact ScalarMatrixRules.map_preimage (basis_graphs (J := J) (f := f) (entries b) graphs) (inc hq)

theorem preserves {z : E} (keep : Preserves D (f z)) : Preserves (finite D f K) (f z) := by
  intro L _ X hx x h
  obtain ⟨Q,hq,rfl⟩ := (normal_form C name arith).mp hx
  have eq : col f (entries b) (f z ∘ x) = f z ∘ col f (entries b) x := by
    funext p
    change (f (entries b p.1) * f z) (x p.2) = (f z * f (entries b p.1)) (x p.2)
    rw [← map_mul,mul_comm,map_mul]
  rw [Set.mem_preimage,eq]
  exact keep hq _ h

#print axioms finite_linear
#print axioms basis_graphs
#print axioms finite_inside
#print axioms least
#print axioms preserves

end Graviterra.ColumnCompanion
end
