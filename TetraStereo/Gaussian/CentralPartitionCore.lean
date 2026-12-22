import TetraStereo.Gaussian.CentralPartitionObstruction
import TetraStereo.Gaussian.CentralPartitionRank

/-!
# Graviterra — exact descent of starting vectors

For a column independent over the visible field and an invariant old
relation P, the input set is exactly the largest unary predicate A
whose full Cartesian power lies in P. In particular the input set is
old and independent of the chosen column. This holds for arbitrary
independent coefficients, well before taking any power-column limit.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable ColumnInvariant
open scoped Classical
variable {V E I : Type} [AddCommGroup V] [Field E] {D L : Old V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {a : I → E}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (I → V)}

def axesOf (P : Set (I → V)) := {x | ∀ i, axis i x ∈ P}

variable [Fintype I]

theorem axes_old (hp : D.has P) : Unary D (axesOf P) := by
  apply D.all (fun i => {v : Unit → V | axis i (v ()) ∈ P})
  intro i
  let k : I → Option Unit := fun j => if j = i then some () else none
  have e (v : Unit → V) : axis i (v ()) = ScalarWitness.plug v 0 ∘ k := by
    funext j
    by_cases d : j = i <;> simp [axis_apply,k,d,ScalarWitness.plug]
  simp only [e]
  exact D.sub k hp

theorem rectangle (hp : H.alg.has P) {v : I → V} (h : ∀ i, v i ∈ axesOf P) : v ∈ P := by
  have e : ∑ i, axis i (v i) = v := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [axis_apply]
    · exact fun _ _ ne => by rw [axis_apply,if_neg (Ne.symm ne)]
    exact fun bad => (bad (Finset.mem_univ j)).elim
  exact e ▸ ColumnInvariant.sum_mem hp (fun i => axis i (v i)) (fun i => h i i)

theorem greatest_axes (hp : H.alg.has P) {A : Set V} (ha : Unary H.alg A) :
    A ⊆ axesOf P ↔ ∀ v : I → V, (∀ i, v i ∈ A) → v ∈ P := by
  refine ⟨fun h _ hv => rectangle hp (fun i => h (hv i)),?_⟩
  intro h x hx i
  apply h
  intro j
  rw [axis_apply]
  split
  · exact hx
  exact H.zero ha

theorem inside_starts (hp : H.alg.has P) (keep : ∀ c : E, ∀ v ∈ P, f c ∘ v ∈ P) :
    axesOf P ⊆ starts f a P := by
  intro x hx
  change (fun i => f (a i) x) ∈ P
  apply rectangle hp
  intro i j
  rw [axis_map]
  exact keep (a i) _ (hx j)

variable (hd : InAmbient H D) (inc : Extends L D) (named : ∀ b : B, Central D (f b.val))
  (keep : ∀ c : E, ∀ v ∈ P, f c ∘ v ∈ P) (hp : D.has P)
  (comm : ∀ c : E, ∀ U : V →+ V, D.has (ScalarTerms.graph U) → Function.Commute U (f c))
  (inv : Invariant D P) (cols : ∀ i, L.has (ScalarTerms.graph (f (a i))))
include hd inc named keep hp comm inv cols

theorem Covers.collapse (h : Covers D L f B) (ind : LinearIndependent B a) :
    starts f a P = axesOf P :=
  Subset.antisymm (fun _ hx i => h.axes hd inc named keep hp comm inv cols ind hx i)
    (inside_starts (hd hp) keep)

theorem Covers.rank (h : Covers D L f B) (r : Ranks H) (ind : LinearIndependent B a) :
    (Fintype.card I : ℝ) * S.G.d (node (starts f a P)) ≤ S.G.d P := by
  rw [h.collapse hd inc named keep hp comm inv cols ind]
  exact axis_rank r (hd (axes_old hp)) (hd hp) (fun i _ hv => hv i)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.axes_old
#print axioms Graviterra.CentralPartition.rectangle
#print axioms Graviterra.CentralPartition.greatest_axes
#print axioms Graviterra.CentralPartition.Covers.collapse
#print axioms Graviterra.CentralPartition.Covers.rank
