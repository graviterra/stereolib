import TetraStereo.Gaussian.ScalarReconstruction

/-!
# Graviterra — raw cuts and rank completion

For an arbitrary collection of unary arithmetic predicates, possibly
uncountable, define the rational diagram it generates and the rank closure.
Preserving the raw tests by inclusion is equivalent to preserving the
entire finite diagram. Its commutant is the graph part of the intersection
closure. The commutant for the rank completion is the graph part of the
completion itself.
-/

noncomputable section
namespace Graviterra.Reconstruction

open Function Set Hat ScalarTerms ScalarTable
variable {S : Hat.System} [Module ℚ (Space S)]
  {I : Type} [Fintype I] {P : Set (I → Space S)}

structure Raw (S : Hat.System) where
  tests : Set (Set (Unit → Space S))
  valid : ∀ Q ∈ tests, Named Q

namespace Raw
variable (R : Raw S)

def carries (D : Old (Space S)) : Prop :=
  ∀ Q ∈ R.tests, D.has Q

def finite : Old (Space S) where
  has := fun P => ∀ D : Old (Space S), WithLinear D ℚ → R.carries D → D.has P
  full := fun D _ _ => D.full
  cap := fun hp hq D h t => D.cap (hp D h t) (hq D h t)
  sub := by intro I J _ _ f P hp D h t; exact D.sub f (hp D h t)
  drop := fun hp D h t => D.drop (hp D h t)
  diag := fun D _ _ => D.diag

theorem into : R.carries R.finite := fun Q h _ _ t => t Q h

theorem lin : WithLinear R.finite ℚ :=
  ⟨fun a _ h _ => h.scalar a,fun _ h _ => h.sum⟩

theorem inc : InAmbient (ambient S) R.finite := fun {_} [_] {_} h =>
  h (table S) (Hat.linear S) R.valid

def completed := ScalarClosed.closure (ranks S) R.inc

theorem inside : InAmbient (ambient S) R.completed :=
  ScalarClosed.inside (ranks S) R.inc

theorem linear : WithLinear R.completed ℚ :=
  ScalarClosed.linear (ranks S) R.inc ℚ R.lin

theorem closed : ScalarGenerated.Closed (ambient S) R.completed :=
  fun {_} [_] {_} => ScalarClosed.closed _ _

theorem seen : R.carries R.completed :=
  fun Q h => ScalarClosed.into _ _ (R.into Q h)

theorem minimal {D : Old (Space S)} (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) (t : R.carries D)
    (hp : R.completed.has P) : D.has P := by
  apply cl hp.1
  intro ε hε
  obtain ⟨Q,hq,d⟩ := hp.2 ε hε
  exact ⟨Q,hq D l t,d⟩

def keeps (T : Module.End ℚ (Space S)) : Prop :=
  ∀ Q ∈ R.tests, ∀ v ∈ Q, T ∘ v ∈ Q

theorem preserves (T : Module.End ℚ (Space S)) : R.keeps T ↔ EndPreserves R.finite T := by
  refine ⟨?_,fun h Q hq => h (R.into Q hq)⟩
  intro ht K _ Q hq
  have l : WithLinear (ScalarClosed.invariant T.toAddMonoidHom) ℚ := by
    constructor
    · intro a v h
      exact (map_smul T a (v false)).symm.trans (congrArg T h)
    intro v h
    exact (map_add T _ _).symm.trans (congrArg T h)
  exact hq _ l ht

theorem arithmetic_preserves (T : Module.End ℚ (Space S)) (ht : Named (ScalarTerms.graph T)) :
    R.keeps T ↔ EndPreserves R.completed T :=
  ⟨fun h => ScalarClosed.keeps (ranks S) R.inc (X := T.toAddMonoidHom) ht
    ((R.preserves T).mp h),fun h Q hq => h (R.seen Q hq)⟩
theorem raw_commutant (Y : Space S → Space S) :
    (∀ T : Module.End ℚ (Space S), R.keeps T → ∀ x, T (Y x) = Y (T x)) ↔
      ScalarTerms.graph Y = meetsOf R.finite (ScalarTerms.graph Y) := by
  simp only [R.preserves]
  exact restricted_commutant R.inc R.lin Y

theorem completed_commutant (Y : Space S → Space S) :
    CommutesWith R.completed ℚ Y ↔ R.completed.has (ScalarTerms.graph Y) :=
  commutant R.inside R.closed R.linear Y

theorem raw_invariant (hp : Named P) :
    (∀ T : Module.End ℚ (Space S), R.keeps T → ∀ x ∈ P, T ∘ x ∈ P) ↔
      P = meetsOf R.finite P := by
  simp only [R.preserves]
  exact restricted_invariant R.inc R.lin hp

theorem completed_invariant (hp : Named P) :
    (∀ T : Module.End ℚ (Space S), EndPreserves R.completed T → ∀ x ∈ P, T ∘ x ∈ P) ↔
      R.completed.has P :=
  invariant R.inside R.closed R.linear hp

theorem raw_orbit (x y : I → Space S) :
    y ∈ hull R.finite x ↔
      ∃ T : Module.End ℚ (Space S), R.keeps T ∧ T ∘ x = y := by
  simp only [R.preserves]
  exact end_orbit _ R.finite R.inc R.lin x y

theorem completed_orbit (x y : I → Space S) :
    y ∈ hull R.completed x ↔
      ∃ T : Module.End ℚ (Space S), EndPreserves R.completed T ∧ T ∘ x = y :=
  end_orbit _ R.completed R.inside R.linear x y

#print axioms minimal
#print axioms preserves
#print axioms arithmetic_preserves
#print axioms raw_commutant
#print axioms completed_commutant
#print axioms raw_invariant
#print axioms completed_invariant
#print axioms raw_orbit
#print axioms completed_orbit

end Raw
end Graviterra.Reconstruction
end
