import TetraStereo.Gaussian.ScalarFrames
import TetraStereo.Gaussian.HatDouble

/-!
# Graviterra — the exchange is an involution on the original vectors

Transport the doubled interchange through a single self-doubling of the
entire arithmetic space. The resulting involution commutes with the frame
selectors and must move the arithmetic table.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable ScalarGenerated

section
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S}

structure Interchange (D : Old (Space S)) (X Y : Space S →+ Space S)
    (J : Space S ≃ₗ[ℚ] Space S) : Prop where
  twice : Involutive J
  forward : ∀ x, J (X x) = Y (J x)
  backward : ∀ x, J (Y x) = X (J x)
  fixed : ∀ {I : Type} [Fintype I] {P : Set (I → Space S)}, D.has P →
    ∀ v, v ∈ P ↔ J ∘ v ∈ P

theorem actual (inc : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (sw : Swap ℚ D X Y) :
    ∃ J, Interchange D X Y J := by
  obtain ⟨g,hg,ge⟩ := double_graphs S
  obtain ⟨j,hj,hxj,hyj,hs⟩ := sw
  let J := g.trans (j.trans g.symm)
  have e (x) : g (J x) = j (g x) := g.apply_symm_apply _
  refine ⟨J,?_,?_,?_,?_⟩
  · intro x
    apply g.injective
    rw [e,e,hj]
  · intro x
    apply g.injective
    rw [e,ge _ hx,hxj,ge _ hy,e]
  · intro x
    apply g.injective
    rw [e,ge _ hy,hyj,ge _ hx,e]
  intro I _ P hP v
  have a : g ∘ (J ∘ v) = j ∘ (g ∘ v) := funext fun _ => e _
  rw [hg (inc hP) v,hg (inc hP) (J ∘ v),a,hs hP]

theorem Interchange.commutes {J : Space S ≃ₗ[ℚ] Space S}
    (h : Interchange D X Y J) {T : Space S → Space S}
    (ht : D.has (ScalarTerms.graph T)) (x : Space S) : J (T x) = T (J x) := by
  have w := (h.fixed ht (ScalarLift.pair x (T x))).mp rfl
  exact Eq.symm w

theorem Interchange.setwise {J : Space S ≃ₗ[ℚ] Space S}
    (h : Interchange D X Y J) {K : Type} [Fintype K] {P : Set (K → Space S)}
    (hp : D.has P) : (fun v => J ∘ v) '' P = P := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact (h.fixed hp v).mp hv
  intro v hv
  exact ⟨J ∘ v,(h.fixed hp v).mp hv,funext fun _ => h.twice _⟩

end

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]
  {A : Type} [Countable A] (cuts : A → Cuts I)

structure Witness (c : Dyadic.Field2) (J : V I u hu ≃ₗ[ℚ] V I u hu)
    : Prop extends Interchange (diagram u hu cuts) (shear I u hu) (action I u hu c) J where
  frames : ∀ e : Selector I, ∀ x, J (frame u hu e x) = frame u hu e (J x)
  moved : ¬ ∀ T ∈ arithmeticOperators I u hu, J ∘ T ∘ J.symm ∈ arithmeticOperators I u hu

theorem witnesses :
    ∃ bad : Set Dyadic.Field2, bad.Countable ∧ ∀ c ∉ bad, ∃ J, Witness u hu cuts c J := by
  obtain ⟨bad,hb,h⟩ := countable_exchange u hu cuts
  refine ⟨bad,hb,?_⟩
  intro c hc
  obtain ⟨J,hJ⟩ := actual (incl (data u hu cuts)) (has_graph _ (stageShear I u hu))
    (Dyadic.arithmetic (dyadic I u hu) c) (h c hc).2
  exact ⟨J,hJ,fun e => hJ.commutes (has_frame u hu cuts e),
    obstruction I u hu c J.toEquiv hJ.forward⟩

theorem witness : ∃ c J, Witness u hu cuts c J := by
  obtain ⟨bad,hb,h⟩ := witnesses u hu cuts
  obtain ⟨c,hc⟩ := Dyadic.outside hb
  exact ⟨c,h c hc⟩

#print axioms actual
#print axioms Interchange.commutes
#print axioms Interchange.setwise
#print axioms witnesses
#print axioms witness

end Graviterra.Gaussian
end
