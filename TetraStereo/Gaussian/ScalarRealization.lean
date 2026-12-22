import TetraStereo.Gaussian.ScalarMaximal

/-!
# Graviterra — two presentations on the same vectors and the same ranks

A coordinate identification g interprets a predicate by its image under g.
At the identity, the shear is not central in the arithmetic table. In the
second identification, that very operator is ordinary scalar multiplication
and central. Conversely the former ordinary scalar loses centrality.
The old predicates and their ranks are identical in both presentations.
-/

noncomputable section
namespace Graviterra.Gaussian

open Set Function Hat Shear ScalarTerms ScalarTable

section
variable {S : Hat.System} [Module ℚ (Space S)] (g : Space S ≃ₗ[ℚ] Space S)

def renamed {K : Type} (P : Set (K → Space S)) := (fun v => g ∘ v) '' P

def presented {K : Type} (P : Set (K → Space S)) : Prop :=
  (ambient S).alg.has (renamed g P)

def rankAt {K : Type} (P : Set (K → Space S)) : ℝ := rank (renamed g P)

def centerAt (X : Space S → Space S) : Prop :=
  presented g (ScalarTerms.graph X) ∧ ∀ T : Space S → Space S,
    presented g (ScalarTerms.graph T) → ∀ x, X (T x) = T (X x)

def inCoordinates (T : Space S → Space S) := g ∘ T ∘ g.symm

theorem renamed_graph {X Y : Space S → Space S} (e : ∀ x, g (X x) = Y (g x)) :
    renamed g (ScalarTerms.graph X) = ScalarTerms.graph Y := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,h,rfl⟩
    exact (e _).symm.trans (congrArg g h)
  intro w h
  refine ⟨g.symm ∘ w,?_,funext fun _ => g.apply_symm_apply _⟩
  apply g.injective
  change g (X (g.symm (w false))) = g (g.symm (w true))
  rwa [e,g.apply_symm_apply,g.apply_symm_apply]

theorem presented_iff (T : Space S → Space S) :
    presented g (ScalarTerms.graph T) ↔
      (ambient S).alg.has (ScalarTerms.graph (inCoordinates g T)) := by
  have e (x) : g (T x) = inCoordinates g T (g x) := by simp [inCoordinates]
  rw [presented,renamed_graph g e]

theorem centerAt_iff {X Y : Space S → Space S} (e : ∀ x, g (X x) = Y (g x)) :
    centerAt g X ↔ Central (ambient S) Y := by
  have showX : presented g (ScalarTerms.graph X) ↔
      (ambient S).alg.has (ScalarTerms.graph Y) := by rw [presented,renamed_graph g e]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨showX.mp hx,?_⟩
    intro T ht x
    have eq (x) : g (inCoordinates g.symm T x) = T (g x) := by simp [inCoordinates]
    have hp : presented g (ScalarTerms.graph (inCoordinates g.symm T)) := by
      rw [presented,renamed_graph g eq]
      exact ht
    obtain ⟨y,rfl⟩ := g.surjective x
    rw [← eq,← e,h _ hp,eq,e]
  rintro ⟨hy,h⟩
  refine ⟨showX.mpr hy,?_⟩
  intro T ht x
  have eT (v) : g (T v) = inCoordinates g T (g v) := by simp [inCoordinates]
  apply g.injective
  rw [e,eT,eT,e,h _ ((presented_iff g T).mp ht)]

end

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

def scalarAt (g : V I u hu ≃ₗ[ℚ] V I u hu) (c : Dyadic.Field2) :=
  g.symm ∘ action I u hu c ∘ g

omit [Module ℚ (V I u hu)] in
theorem central_ordinary (c : Dyadic.Field2) :
    Central (ambient (model I u hu)) (action I u hu c) :=
  ⟨Dyadic.arithmetic (dyadic I u hu) c,
    fun _ ht => Dyadic.ordinary_central (dyadic I u hu) c ht⟩

omit [Module ℚ (V I u hu)] in
theorem noncentral_shear :
    ¬ Central (ambient (model I u hu)) (shear I u hu) := by
  obtain ⟨x,h⟩ := shear_not_central I u hu
  exact fun hc => h (hc.2 _ (has_graph _ (stageCube I u hu)) x).symm

structure Reversal (c : Dyadic.Field2) (g : V I u hu ≃ₗ[ℚ] V I u hu) : Prop where
  same : ∀ {K : Type} [Fintype K] {P : Set (K → V I u hu)}, (observed I u hu).has P →
    presented g P ∧ renamed g P = P ∧ rankAt g P = rank P
  original : Central (ambient (model I u hu)) (action I u hu c) ∧
    ¬ Central (ambient (model I u hu)) (shear I u hu)
  alternative : centerAt g (shear I u hu) ∧ ¬ centerAt g (action I u hu c)
  scalar : (fun x => shear I u hu x) = scalarAt I u hu g c

variable {I} {c : Dyadic.Field2} {g : V I u hu ≃ₗ[ℚ] V I u hu}

theorem reversal (h : Witness u hu (codes I) c g) : Reversal I u hu c g := by
  have a := central_ordinary I u hu c
  have b := noncentral_shear I u hu
  refine ⟨?_,⟨a,b⟩,⟨(centerAt_iff g h.forward).mpr a,
    fun h' => b ((centerAt_iff g h.backward).mp h')⟩,?_⟩
  · intro K _ P hp
    have e : renamed g P = P := h.setwise hp
    rw [presented,rankAt,e]
    exact ⟨ScalarGenerated.incl (data u hu (codes I)) hp,rfl,rfl⟩
  funext x
  exact (g.symm_apply_apply (shear I u hu x)).symm.trans (congrArg g.symm (h.forward x))

#print axioms centerAt_iff
#print axioms central_ordinary
#print axioms noncentral_shear
#print axioms reversal

end Graviterra.Gaussian
end
