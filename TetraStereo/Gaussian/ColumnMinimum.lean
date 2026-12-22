import TetraStereo.Gaussian.ColumnMinimumDiagram
import TetraStereo.Gaussian.ScalarIteration

/-!
# Graviterra — reducing the power-column test to invariant old relations

For one arithmetic operator and each finite arity, the worst old
relation exists. It is stable under every old graph map commuting with
the operator. For an operator preserving the old diagram all old graph
maps commute automatically. Thus both the unit test and the test on the
smaller class of relations stable under all maps suffice.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Function Hat ScalarTerms ScalarIteration
variable {S : Hat.System} {D : Old (Space S)} {T X : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J]

def cost (X : Space S →+ Space S) (P : Set (Index n J → Space S)) :=
  Hat.rank P - ((n:ℝ)+1) * Hat.rank (list X P)

omit [Fintype J] in
theorem list_stable (eq : ∀ x, T (X x) = X (T x))
    {v : Index n J → Space S} (h : v ∈ list X univ) : T ∘ v ∈ list X univ := by
  refine ⟨mem_univ _,(ScalarTable.res_zero _ _ _ _).mpr ?_⟩
  intro i
  exact (congrArg T ((ScalarTable.res_zero _ _ _ _).mp h.2 i)).trans (eq _)

omit [Fintype J] in
lemma cost_eq (X : Space S →+ Space S) (P : Set (Index n J → Space S)) :
    cost X P = value 1 (fun _ : Unit => (n:ℝ)+1) (fun _ => list X univ) P := by
  have e : P ∩ list X univ = list X P := by
    ext v
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩
  simp only [cost,value,e,Fintype.sum_unique,one_mul]

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (lin : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X))

include hd cl lin hx

theorem worst (n : ℕ) (J : Type) [Fintype J] :
    ∃ P : Set (Index n J → Space S), D.has P ∧
      (∀ Q : Set (Index n J → Space S), D.has Q → cost X P ≤ cost X Q) ∧
      (∀ Q : Set (Index n J → Space S), D.has Q → cost X Q ≤ cost X P → Q ⊆ P) ∧
      ∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) →
        (∀ x, T (X x) = X (T x)) → ∀ v ∈ P, T ∘ v ∈ P := by
  let W : Unit → Set (Index n J → Space S) := fun _ => list X univ
  have hw : ∀ j, (ambient S).alg.has (W j) := fun _ => labeled hx (ambient S).alg.full
  obtain ⟨P,hp,m,g,k⟩ := weighted hd cl lin 1 (fun _ => (n:ℝ)+1) W
    (fun _ => by positivity) hw
  refine ⟨P,hp,?_,?_,fun T h e => k _ h (fun _ _ hv => list_stable e hv)⟩
  · intro Q hq
    rw [cost_eq,cost_eq]
    exact m _ hq
  intro Q hq e
  rw [cost_eq,cost_eq] at e
  exact g _ hq e

theorem density (n : ℕ)
    (check : ∀ {J : Type} [Fintype J] {P : Set (Index n J → Space S)}, D.has P →
      (∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) →
        (∀ x, T (X x) = X (T x)) → ∀ v ∈ P, T ∘ v ∈ P) →
      ((n:ℝ)+1)*Hat.rank (list X P) ≤ Hat.rank P) : Density D X n := by
  intro J _ Q hq
  obtain ⟨P,hp,m,_,k⟩ := worst hd cl lin hx n J
  exact sub_nonneg.mp ((sub_nonneg.mpr (check hp k)).trans (m Q hq))

theorem density_units (n : ℕ)
    (check : ∀ {J : Type} [Fintype J] {P : Set (Index n J → Space S)}, D.has P →
      (∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) → Bijective T →
        (∀ x, T (X x) = X (T x)) → ∀ v ∈ P, T ∘ v ∈ P) →
      ((n:ℝ)+1)*Hat.rank (list X P) ≤ Hat.rank P) : Density D X n := by
  apply density hd cl lin hx n
  intro J _ P h k
  exact check h (fun T t _ => k T t)

theorem density_preserves (h : ScalarTable.Preserves D X) (n : ℕ)
    (check : ∀ {J : Type} [Fintype J] {P : Set (Index n J → Space S)}, D.has P →
      (∀ T : Space S →+ Space S, D.has (ScalarTerms.graph T) → ∀ v ∈ P, T ∘ v ∈ P) →
      ((n:ℝ)+1)*Hat.rank (list X P) ≤ Hat.rank P) : Density D X n := by
  apply density hd cl lin hx n
  intro J _ P hp k
  exact check hp (fun T t => k T t (commute h t))

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.list_stable
#print axioms Graviterra.ColumnMinimum.worst
#print axioms Graviterra.ColumnMinimum.density
#print axioms Graviterra.ColumnMinimum.density_units
#print axioms Graviterra.ColumnMinimum.density_preserves
