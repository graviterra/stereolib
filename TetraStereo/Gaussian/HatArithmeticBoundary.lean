import TetraStereo.Gaussian.HatArithmeticLists

/-!
# Graviterra — closing the diagonal height cuts

Entropy closure turns each strict scalar cut into the weak cut at the
same height. To transport this assertion through a natural change of
coordinates, use the arithmetic graph of that change and the arithmetic
closure of an invariant subgroup. No continuity assumption on arbitrary
center-linear operators enters the proof.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Set Extension ScalarWitness
attribute [local instance] Entropy.metric

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  {I : Type} [Fintype I] {C : I → Set ℝ} {P : AddSubgroup (I → Space S)}
  {E : Coordinates S I}

local instance (priority := high) scalarBoundary : Module (Center S) (Space S) := action S

theorem IsThreshold.endpoint {A : Set ℝ} (h : IsThreshold A) :
    0 ≤ sSup A ∧ sSup A ≤ 1 ∧ ∀ x ∈ A, x ≤ sSup A := by
  rcases h with ⟨r,hr,hr',rfl⟩|⟨r,hr,hr',rfl⟩
  · rw [csSup_Iic]
    exact ⟨hr,hr',fun _ hx => hx⟩
  rw [csSup_Iio]
  exact ⟨hr.le,hr',fun _ hx => (show _ < r from hx).le⟩

omit [Module ℚ (Space S)] in
lemma arithmetic_closed {Q : Set (I → Space S)} (h : Named Q) : IsClosed Q := by
  obtain ⟨L,rfl⟩ := h
  exact Entropy.closed L

open scoped Classical in
def place (i : I) (z : Unit → Space S) : I → Space S :=
  plug z 0 ∘ fun j => if j = i then some () else none

omit [Fintype I] [Module ℚ (Space S)] in
lemma place_at (i : I) (z : Unit → Space S) : place i z i = z () := by
  simp [place,plug]

omit [Fintype I] [Module ℚ (Space S)] in
lemma place_off {i j : I} (e : j ≠ i) (z : Unit → Space S) : place i z j = 0 := by
  simp [place,plug,e]

omit [Module ℚ (Space S)] in
lemma assemble (y : I → Space S) {Q : Set (I → Space S)} (hq : Named Q)
    (h : ∀ i, place i (fun _ => y i) ∈ Q) : y ∈ Q := by
  classical
  obtain ⟨L,rfl⟩ := hq
  let a := fun i => place i (fun _ => y i)
  have hs (s : Finset I) : ∑ i ∈ s, a i ∈ hat L := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact hat_zero L
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hat_add L (h i) ih
  have e : ∑ i, a i = y := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · exact place_at _ _
    · intro i _ hi
      exact place_off (Ne.symm hi) _
    exact fun hj => (hj (Finset.mem_univ _)).elim
  exact e ▸ hs Finset.univ

include d hn

lemma close_cut {A : Set ℝ} (h : IsThreshold A) :
    closure {z : Unit → Space S | height (z ()) ∈ A} = weak S (sSup A) := by
  rcases h with ⟨r,hr,hr',rfl⟩|⟨r,hr,hr',rfl⟩
  · rw [csSup_Iic]
    obtain ⟨P,hP,_⟩ := weak_data d hn hr hr'
    exact (arithmetic_closed (show Named (weak S r) from ⟨P,hP⟩)).closure_eq
  rw [csSup_Iio]
  exact strict_closure d hn hr hr'

lemma extend_rectangle (hc : ∀ i, IsThreshold (C i)) {Q : Set (I → Space S)} (hq : Named Q)
    (hs : ∀ x : I → Space S, (∀ i, height (x i) ∈ C i) → x ∈ Q) :
    ∀ x : I → Space S, (∀ i, height (x i) ≤ sSup (C i)) → x ∈ Q := by
  classical
  intro x hx
  apply assemble x hq
  intro i
  have ha : Named {z : Unit → Space S | place i z ∈ Q} :=
    named_sub (fun j => if j = i then some () else none) hq
  have h : {z : Unit → Space S | height (z ()) ∈ C i} ⊆ {z | place i z ∈ Q} := by
    intro z hz
    apply hs
    intro j
    by_cases e : j = i
    · subst j
      rw [place_at]
      exact hz
    rw [place_off e,zero_height d hn]
    exact (hc j).zero
  have e := closure_minimal h (arithmetic_closed ha)
  rw [close_cut d hn (hc i)] at e
  exact e (show (fun _ : Unit => x i) ∈ weak S (sSup (C i)) from hx i)

theorem closed_equations (hc : ∀ i, IsThreshold (C i)) (he : Natural E) :
    Equations (Center S) {x : I → Space S | ∀ i, height (E x i) ≤ sSup (C i)} := by
  choose b hb using fun i => full_interval d hn _ (hc i).endpoint.1 (hc i).endpoint.2.1
  obtain ⟨u,l,hu⟩ := free_vector d hn
  apply finite_of_diagonal u l hu E he _ b
  intro x
  exact forall_congr' fun i => (hb i) ▸ (test_height d hn (E x i) (b i)).symm

theorem boundaries (hp : Reflective P) (hc : ∀ i, IsThreshold (C i)) (he : Natural E)
    (h : ∀ x, x ∈ P ↔ ∀ i, height (E x i) ∈ C i) :
    closure (P : Set (I → Space S)) = {x | ∀ i, height (E x i) ≤ sSup (C i)} := by
  have ht := (reflective_iff P).mp hp
  have stable : Entropy.Stable P := fun T hT _ => ht (promote T hT)
  have hn' := Entropy.closure_named P stable
  refine Set.Subset.antisymm (closure_minimal ?_
    (arithmetic_closed (equations_named (closed_equations d hn hc he)))) ?_
  · intro x hx i
    exact (hc i).endpoint.2.2 _ ((h x).mp hx i)
  obtain ⟨u,l,hu⟩ := free_vector d hn
  have hg : (ambient S).alg.has (ScalarTable.plot E) := equations_named (he.graph u l hu)
  have hi : Named (E '' closure (P : Set (I → Space S))) :=
    ScalarTable.image_has (H := ambient S) hg hn'
  have hs (y : I → Space S) (hy : ∀ i, height (y i) ∈ C i) :
      y ∈ E '' closure (P : Set (I → Space S)) :=
    ⟨E.symm y,subset_closure ((h _).mpr (by rwa [E.apply_symm_apply])),E.apply_symm_apply _⟩
  intro x hx
  exact E.injective.mem_set_image.mp (extend_rectangle d hn hc hi hs (E x) hx)

#print axioms close_cut
#print axioms extend_rectangle
#print axioms closed_equations
#print axioms boundaries

end Graviterra.Hat.Arithmetic.Vectors
