import TetraStereo.Gaussian.PrimaryDensities
import Mathlib.Topology.UniformSpace.Equiv
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Graviterra — transporting the completed block diagrams

The same term distances are integrated against two densities. Equal
essential support gives a uniform equivalence of the two complete spaces.
The term evaluations may identify distinct syntax. The extension is unique,
respects continuous operations, and is an order isomorphism if the terms
contain a continuous meet.
-/

noncomputable section
namespace Graviterra.Primary.Transport

open MeasureTheory Set
variable {S M N : Type*} [MetricSpace M] [MetricSpace N]

def Small (e : S → M) (f : S → N) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist (e s) (e t) < δ → dist (f s) (f t) < ε

theorem small_zero {e : S → M} {f : S → N} (H : Small e f) {s t : S}
    (he : e s = e t) : f s = f t := by
  apply dist_le_zero.mp
  by_contra! h
  obtain ⟨δ, hδ, ht⟩ := H _ h
  exact (lt_irrefl _) (ht s t (by rwa [he, dist_self]))

theorem extend [CompleteSpace N] {e : S → M} {f : S → N}
    (he : DenseRange e) (H : Small e f) :
    ∃ g : M → N, UniformContinuous g ∧ ∀ s, g (e s) = f s := by
  let p := fun y : Set.range e => Classical.choose y.property
  have ep (y : Set.range e) : e (p y) = y.val := Classical.choose_spec y.property
  have cont : UniformContinuous (f ∘ p) := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, ht⟩ := H _ hε
    refine ⟨δ, hδ, ?_⟩
    intro x y h
    exact ht _ _ (by rw [ep, ep]; exact h)
  have hd : Dense (Set.range e) := he
  refine ⟨hd.extend (f ∘ p), hd.uniformContinuous_extend cont, ?_⟩
  intro s
  let y : Set.range e := ⟨e s,s,rfl⟩
  exact (hd.extend_of_ind cont y).trans (small_zero H (ep y))

theorem equivalence [CompleteSpace M] [CompleteSpace N] {e : S → M} {f : S → N}
    (he : DenseRange e) (hf : DenseRange f) (H : Small e f) (J : Small f e) :
    ∃ g : M ≃ᵤ N, ∀ s, g (e s) = f s := by
  obtain ⟨g, hg, eg⟩ := extend he H
  obtain ⟨k, hk, ek⟩ := extend hf J
  have left : k ∘ g = id := he.equalizer (hk.continuous.comp hg.continuous)
    continuous_id (funext fun s => by simp [eg, ek])
  have right : g ∘ k = id := hf.equalizer (hg.continuous.comp hk.continuous)
    continuous_id (funext fun s => by simp [eg, ek])
  exact ⟨⟨⟨g,k,congrFun left,congrFun right⟩,hg,hk⟩,eg⟩

theorem unique {e : S → M} (he : DenseRange e) {g k : M ≃ᵤ N}
    (h : ∀ s, g (e s) = k (e s)) : g = k :=
  DFunLike.ext _ _ (congrFun (he.equalizer g.continuous k.continuous (funext h)))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

structure Distances (S X : Type*) [MeasurableSpace X] where
  d : S → S → X → ℝ
  bound : ℝ
  meas : ∀ s t, Measurable (d s t)
  bounds : ∀ s t x, 0 ≤ d s t x ∧ d s t x ≤ bound

def Distances.reads (D : Distances S X) (u : Density μ) (e : S → M) : Prop :=
  ∀ s t, dist (e s) (e t) = ∫ x, u.val x * D.d s t x ∂μ

theorem Distances.small (D : Distances S X) {u v : Density μ} {e : S → M} {f : S → N}
    (H : u.Dominates v) (a : D.reads u e) (b : D.reads v f) : Small e f := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := u.modulus v H D.bound hε
  refine ⟨δ, hδ, ?_⟩
  intro s t ht
  rw [b]
  rw [a] at ht
  exact h _ (D.meas s t) (D.bounds s t) ht

theorem Distances.transport [CompleteSpace M] [CompleteSpace N]
    (D : Distances S X) {u v : Density μ} {e : S → M} {f : S → N}
    (H : ∀ᵐ x ∂μ, 0 < u.val x ↔ 0 < v.val x)
    (he : DenseRange e) (hf : DenseRange f) (a : D.reads u e) (b : D.reads v f) :
    ∃! g : M ≃ᵤ N, ∀ s, g (e s) = f s := by
  have z := (u.positivity_iff v).mp H
  have uv := (u.dominates_iff v).mpr (fun s hs => (z s hs).mp)
  have vu := (v.dominates_iff u).mpr (fun s hs => (z s hs).mpr)
  obtain ⟨g,hg⟩ := equivalence he hf (D.small uv a b) (D.small vu b a)
  exact ⟨g,hg,fun k hk => unique he fun s => (hk s).trans (hg s).symm⟩

/-- This applies also to operators that change the arity of a predicate. -/
theorem operation {M' N' : Type*} [MetricSpace M'] [MetricSpace N']
    {e : S → M} (he : DenseRange e) (g : M ≃ᵤ N) (k : M' ≃ᵤ N')
    {a : M → M'} {b : N → N'} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ s, k (a (e s)) = b (g (e s))) (x : M) : k (a x) = b (g x) :=
  congrFun (he.equalizer (k.continuous.comp ha) (hb.comp g.continuous) (funext h)) x

theorem order [SemilatticeInf M] [SemilatticeInf N] {e : S → M}
    (he : DenseRange e) (g : M ≃ᵤ N)
    (ha : Continuous (fun x : M × M => x.1 ⊓ x.2))
    (hb : Continuous (fun x : N × N => x.1 ⊓ x.2))
    (h : ∀ s t, g (e s ⊓ e t) = g (e s) ⊓ g (e t))
    (x y : M) : x ≤ y ↔ g x ≤ g y := by
  have ht : Continuous (Prod.map g g) := g.continuous.prodMap g.continuous
  have hm : g (x ⊓ y) = g x ⊓ g y :=
    congrFun ((he.prodMap he).equalizer (g.continuous.comp ha)
      (hb.comp ht) (funext fun st => h st.1 st.2)) (x,y)
  rw [← inf_eq_left, ← inf_eq_left, ← hm, g.injective.eq_iff]

end Graviterra.Primary.Transport

#print axioms Graviterra.Primary.Transport.Distances.transport
#print axioms Graviterra.Primary.Transport.operation
#print axioms Graviterra.Primary.Transport.order
