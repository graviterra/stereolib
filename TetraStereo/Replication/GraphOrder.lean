import TetraStereo.Replication.GraphEdges

/-!
# Orders and weighted paths

Each edge points from the earlier to the later vertex. The natural
recursion counts paths ending at a vertex, including its singleton
path. Extending a path along an edge multiplies its weight by the
edge's own forbidden length minus one.
-/

noncomputable section
namespace Replication.GraphMargin
open Finset

universe u
variable {I : Type u} [Fintype I]

omit [Fintype I] in
def ordered (G : Graph I) (f : I → ℕ) (i j : I) : ℝ :=
  if f j < f i then G.q i j else 0

omit [Fintype I] in
theorem order_form (G : Graph I) (f : I → ℕ) (hf : Function.Injective f) :
    Form G (ordered G f) := by
  refine ⟨fun i => by simp [ordered], fun i j => ?_⟩
  rcases lt_trichotomy (f j) (f i) with h|h|h
  · simpa [ordered, h, not_lt.mpr h.le] using pure (G.q i j)
  · obtain rfl := hf h
    simpa [ordered, G.diag] using pure 0
  · rw [G.symm]
    simpa [ordered, h, not_lt.mpr h.le] using (pure (G.q j i)).swap

/-- Path weight by last vertex. The term 1 counts the singleton path. -/
def paths (G : Graph I) (f : I → ℕ) (i : I) : ℕ :=
  1 + ∑ j, if _h : f j < f i then G.q i j * paths G f j else 0
termination_by f i

theorem paths_fixed (G : Graph I) (f : I → ℕ) :
    step (ordered G f) (fun i => (paths G f i : ℝ)) = fun i => (paths G f i : ℝ) := by
  funext i
  unfold step
  conv_rhs => rw [paths]
  push_cast
  apply congrArg (1 + ·)
  apply sum_congr rfl
  intro j _
  by_cases h : f j < f i <;> simp [ordered, h]

theorem order_feasible (G : Graph I) (f : I → ℕ) (_hf : Function.Injective f) :
    ∃ n : I → ℕ, step (ordered G f) (fun i => (n i:ℝ)) = fun i => (n i:ℝ) :=
  ⟨paths G f, paths_fixed G f⟩

/-- The triangular equations determine all real coordinates, without sign assumptions. -/
theorem order_unique (G : Graph I) (f : I → ℕ) {x y : I → ℝ}
    (hx : step (ordered G f) x = x) (hy : step (ordered G f) y = y) : x = y := by
  funext i
  induction i using (measure f).wf.induction with
  | h i ih =>
    refine (congrFun hx i).symm.trans (Eq.trans ?_ (congrFun hy i))
    unfold step
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : f j < f i
    · rw [ih j e]
    · simp [ordered, e]

theorem order_eq_paths (G : Graph I) (f : I → ℕ) {x : I → ℝ}
    (hx : step (ordered G f) x = x) : x = fun i => (paths G f i : ℝ) :=
  order_unique G f hx (paths_fixed G f)

/-- A path ending at i is either a singleton, or an earlier endpoint j,
a choice of one of the q edge labels, and a path ending at j. There are
no extensions along a nonedge, since it offers no label. -/
def Route {V : Type u} (G : Graph V) (f : V → ℕ) (i : V) : Type u :=
  Unit ⊕ Σ j : V, if _h : f j < f i then Fin (G.q i j) × Route G f j else ULift.{u} Empty
termination_by f i

theorem route_count (G : Graph I) (f : I → ℕ) (i : I) :
    Finite (Route G f i) ∧ ∀ [Fintype (Route G f i)], Fintype.card (Route G f i) = paths G f i := by
  induction i using (measure f).wf.induction with
  | h i ih =>
    let T := fun j : I => if f j < f i then Fin (G.q i j) × Route G f j else ULift.{u} Empty
    haveI ht (j : I) : Finite (T j) := by
      unfold T
      split
      · rename_i e
        haveI := (ih j e).1
        infer_instance
      · infer_instance
    have he : Route G f i = (Unit ⊕ Σ j, T j) := by
      rw [Route]
      simp only [T, dite_eq_ite]
    rw [he]
    classical
    letI ti (j) : Fintype (T j) := Fintype.ofFinite _
    letI canonical : Fintype (Unit ⊕ Σ j, T j) := inferInstance
    refine ⟨inferInstance, ?_⟩
    intro inst
    rw [Subsingleton.elim inst canonical]
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_unit, paths]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : f j < f i
    · haveI : Finite (Route G f j) := (ih j e).1
      letI := Fintype.ofFinite (Route G f j)
      rw [dif_pos e]
      have eq : T j = (Fin (G.q i j) × Route G f j) := if_pos e
      exact (Fintype.card_congr (Equiv.cast eq)).trans (by simp [(ih j e).2])
    · rw [dif_neg e]
      have eq : T j = ULift.{u} Empty := if_neg e
      exact (Fintype.card_congr (Equiv.cast eq)).trans (by simp)

theorem total_paths (G : Graph I) (f : I → ℕ) :
    ∃ ft : Fintype (Σ i, Route G f i), @Fintype.card _ ft = ∑ i, paths G f i := by
  classical
  haveI hf (i : I) : Finite (Route G f i) := (route_count G f i).1
  letI tf (i : I) : Fintype (Route G f i) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_sigma]
  exact sum_congr rfl fun i _ => (route_count G f i).2

#print axioms route_count
#print axioms total_paths
#print axioms order_form
#print axioms paths_fixed
#print axioms order_feasible
#print axioms order_unique
#print axioms order_eq_paths
end Replication.GraphMargin
