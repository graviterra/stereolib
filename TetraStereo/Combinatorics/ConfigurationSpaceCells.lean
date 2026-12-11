import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Logic.Relation

/-! # Configuration components from a finite partition

The ambient type is the admissible realization space itself. A contact must
contain an allowed point of the second cell in the relative closure of the first.
Merely intersecting the closures of two cells gives an unsound motion test.
The theorem concerns connected components. In semialgebraic sets over the
reals these are also path components.
-/

namespace TetraStereo.Combinatorics.ConfigurationSpaceCells

open Set

/-- Two states under any specified elementary motions and relabellings are
equivalent exactly when every invariant binary predicate agrees on them.
The separating predicate may be class membership; this makes no assumption
about what can be measured in a laboratory. -/
theorem equiv_iff_invariant_observations {S : Type*} (move : S → S → Prop) (x y : S) :
    Relation.EqvGen move x y ↔ ∀ p : S → Prop,
      (∀ a b, move a b → (p a ↔ p b)) → (p x ↔ p y) := by
  constructor
  · intro h p stable
    induction h with
    | rel a b h => exact stable a b h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ha hb => exact ha.trans hb
  · intro hall
    apply (hall (Relation.EqvGen move x) ?_).mp (.refl x)
    intro a b hab
    exact ⟨fun ha => .trans x a b ha (.rel a b hab),
      fun hb => .trans x b a hb (.symm a b (.rel a b hab))⟩

/-- Every invariant readout has exactly one interpretation on realized classes. -/
theorem unique_readout {S D : Type*} (move : S → S → Prop) (readout : S → D)
    (stable : ∀ a b, move a b → readout a = readout b) :
    ∃! f : Quot move → D, ∀ x, f (Quot.mk move x) = readout x := by
  refine ⟨Quot.lift readout stable, fun _ => rfl, ?_⟩
  intro f hf
  funext q
  induction q using Quot.ind with
  | _ x => exact hf x

variable {X I : Type*} [TopologicalSpace X] [Finite I]

def cell (loc : X → I) (i : I) : Set X := {x | loc x = i}

def Touch (loc : X → I) (i j : I) : Prop :=
  ∃ z ∈ closure (cell loc i), loc z = j

abbrev Reach (loc : X → I) := Relation.EqvGen (Touch loc)

/-- Finite unions of cells closed under outgoing contacts are relatively closed. -/
theorem closed_of_stable (loc : X → I) (p : I → Prop)
    (stable : ∀ i j, p i → Touch loc i j → p j) : IsClosed {x | p (loc x)} := by
  classical
  have e : {x | p (loc x)} = ⋃ i : Subtype p, cell loc i.val := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨loc x, hx⟩, rfl⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      change p (loc x)
      rw [show loc x = i.val from hi]
      exact i.property
  apply isClosed_of_closure_subset
  intro x hx
  rw [e, closure_iUnion_of_finite] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact stable _ _ i.property ⟨x, hi, rfl⟩

theorem reach_clopen (loc : X → I) (i : I) : IsClopen {x | Reach loc i (loc x)} := by
  constructor
  · exact closed_of_stable loc _ fun j k hj h =>
      Relation.EqvGen.trans i j k hj (.rel j k h)
  · apply isClosed_compl_iff.mp
    exact closed_of_stable loc (fun j => ¬ Reach loc i j) fun j k hj h hk =>
        hj (.trans i k j hk (.symm j k (.rel j k h)))

/-- Finite connected cells and their allowed contacts classify the components,
with no regular-cell, frontier, manifold or dimension hypothesis. -/
theorem component_iff_reach (loc : X → I) (rep : I → X)
    (inside : ∀ i, loc (rep i) = i) (conn : ∀ i, IsPreconnected (cell loc i))
    (x y : X) : connectedComponent x = connectedComponent y ↔ Reach loc (loc x) (loc y) := by
  have localEq (z : X) : connectedComponent (rep (loc z)) = connectedComponent z :=
    connectedComponent_eq ((conn _).subset_connectedComponent (inside _) rfl)
  constructor
  · intro h
    exact (reach_clopen loc (loc x)).connectedComponent_subset
      (show Reach loc (loc x) (loc x) from .refl _) (h.symm ▸ mem_connectedComponent)
  · intro h
    have liftReach {i j : I} (r : Reach loc i j) :
        connectedComponent (rep i) = connectedComponent (rep j) := by
      induction r with
      | rel i j t =>
        obtain ⟨z, hz, hloc⟩ := t
        have hz' := connectedComponent_eq
          ((conn i).closure.subset_connectedComponent (subset_closure (inside i)) hz)
        exact hz'.trans (hloc ▸ localEq z).symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ha hb => exact ha.trans hb
    exact (localEq x).symm.trans ((liftReach h).trans (localEq y))

/-- A permitted relabelling may change the cell decomposition. Only the
cell containing the relabelled target is needed. In locally path-connected
spaces this tests the existence of an actual continuous path. -/
theorem motion_mod_relabelling_iff [LocPathConnectedSpace X] {A : Type*}
    (act : A → X → X) (loc : X → I) (rep : I → X)
    (inside : ∀ i, loc (rep i) = i) (conn : ∀ i, IsPreconnected (cell loc i))
    (x y : X) : (∃ a, Joined x (act a y)) ↔ ∃ a, Reach loc (loc x) (loc (act a y)) := by
  apply exists_congr
  intro a
  rw [← component_iff_reach loc rep inside conn, ← mem_pathComponent_iff,
      pathComponent_eq_connectedComponent]
  exact ⟨connectedComponent_eq, fun h => h.symm ▸ mem_connectedComponent⟩

end TetraStereo.Combinatorics.ConfigurationSpaceCells
