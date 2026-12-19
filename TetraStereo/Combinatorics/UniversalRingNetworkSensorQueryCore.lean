import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import TetraStereo.Combinatorics.UniversalRingBoundaryDecision

/-!
# Realizability and closure under simultaneous, exact bond locks

A quantifier-free condition on the whole table may combine chemical
constraints, geometric asymmetry, and observation symmetry. The two
queries below use the same centre for every lock, even as a neighbourhood
shrinks. No clearance, regularity or central-cell assumption is needed.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
open Equiv Set HexagonStrip Universal UniversalStereo Universal.Choice.Orbit
open Universal.Energy.Scale Recover

variable {I : Type}

def feasible (bond : I → I → Prop) (D : Table I) (f : Formula (I × I)) : Set (Table I) :=
  {E | (∃ q : I → V, Function.Injective q ∧ table q = E) ∧
    (∀ i j, bond i j → E (i,j) = D (i,j)) ∧ f.Holds E}

variable (atoms : List I) (bond : I → I → Prop) (f : Formula (I × I))

private theorem allPairs (full : ∀ i, i ∈ atoms) : ∀ i, i ∈ atoms.product atoms :=
  fun _ => List.mem_product.mpr ⟨full _,full _⟩

private theorem emptyCase (full : ∀ i, i ∈ atoms) (h : atoms = []) (D : Table I) :
    (D ∈ feasible bond D f ↔ f.Holds D) ∧ ∀ E : Table I, E = D := by
  have no (i : I) : False := List.not_mem_nil (h ▸ full i)
  exact ⟨⟨fun e => e.2.2,fun e =>
    ⟨⟨fun _ => 0, fun i => (no i).elim, funext fun i => (no i.1).elim⟩,
     fun _ _ _ => rfl,e⟩⟩, fun _ => funext fun i => (no i.1).elim⟩

private abbrev Both (I : Type) := (I × I) ⊕ (I × I)

variable [DecidableRel bond]

private def locks : Formula (Both I) :=
  .all atoms fun i => .all atoms fun j =>
    if bond i j then .eq (.var (.inl (i,j))) (.var (.inr (i,j))) else .top

private theorem locks_iff (full : ∀ i, i ∈ atoms) (D E : Table I) :
    (locks atoms bond).Holds (Sum.elim E D) ↔ ∀ i j, bond i j → E (i,j) = D (i,j) := by
  simp only [locks, Formula.holds_all, full, true_implies]
  exact forall_congr' fun i => forall_congr' fun j => by
    by_cases h : bond i j <;> simp [h]

variable [DecidableEq I]

private def test (key : I) : Formula (Both I) :=
  .and ((Decision.feasibleF atoms [] key).rename Sum.inl)
    (.and (locks atoms bond) (f.rename Sum.inl))

private theorem test_iff (full : ∀ i, i ∈ atoms) (key : I) (D E : Table I) :
    (test atoms bond f key).Holds (Sum.elim E D) ↔ E ∈ feasible bond D f := by
  simp only [test, Formula.Holds, Formula.holds_rename, locks_iff atoms bond full,
    show Sum.elim E D ∘ Sum.inl = E from rfl, Decision.feasibleF_iff atoms [] full]
  simp [feasible, Decision.family, Realizes]

def existsF : Formula (I × I) :=
  if h : atoms = [] then f else
    someF (atoms.product atoms) (atoms.head h, atoms.head h)
      (test atoms bond f (atoms.head h))

theorem existsF_iff (full : ∀ i, i ∈ atoms) (D : Table I) :
    (existsF atoms bond f).Holds D ↔ (feasible bond D f).Nonempty := by
  unfold existsF
  split
  · rename_i h
    obtain ⟨hd, uniq⟩ := emptyCase atoms bond f full h D
    exact ⟨fun e => ⟨D,hd.mpr e⟩,fun ⟨E,e⟩ => hd.mp (uniq E ▸ e)⟩
  rw [someF_iff _ (allPairs atoms full)]
  exact exists_congr fun E => test_iff atoms bond f full _ D E

private def insideF (key : I) : Formula (Unit ⊕ (I × I)) :=
  someF (atoms.product atoms) (.inl ())
    (.and ((test atoms bond f key).rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)))
      (ltF (atoms.product atoms) (Sum.inr ∘ Sum.inr) Sum.inl (.var (.inr (.inl ())))))

def arbitrarilyF : Formula (I × I) :=
  if h : atoms = [] then f else
    everyF [()] (atoms.head h, atoms.head h)
      ((Formula.lt 0 (.var (.inl ()))).imp (insideF atoms bond f (atoms.head h)))

variable [Fintype I]

private theorem insideF_iff (full : ∀ i, i ∈ atoms) (key : I)
    (D : Table I) (r : Unit → ℝ) (hr : 0 < r ()) :
    (insideF atoms bond f key).Holds (Sum.elim r D) ↔
      ∃ E ∈ feasible bond D f, dist D E < r () := by
  rw [insideF, someF_iff _ (allPairs atoms full)]
  apply exists_congr
  intro E
  have u : Sum.elim E (Sum.elim r D) ∘
      Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) = Sum.elim E D := by
    funext x
    cases x <;> rfl
  rw [Formula.Holds, Formula.holds_rename, u, test_iff atoms bond f full,
    ltF_iff _ (allPairs atoms full) _ _
      (Expr.var (Sum.inr (Sum.inl ()) : (I × I) ⊕ (Unit ⊕ (I × I)))) (Sum.elim E (Sum.elim r D)) hr]
  rfl

theorem arbitrarilyF_iff (full : ∀ i, i ∈ atoms) (D : Table I) :
    (arbitrarilyF atoms bond f).Holds D ↔ D ∈ closure (feasible bond D f) := by
  unfold arbitrarilyF
  split
  · rename_i h
    obtain ⟨hd, uniq⟩ := emptyCase atoms bond f full h D
    refine ⟨fun e => subset_closure (hd.mpr e),fun c => ?_⟩
    obtain ⟨E,e,_⟩ := Metric.mem_closure_iff.mp c 1 one_pos
    exact hd.mp (uniq E ▸ e)
  · rename_i h
    rw [everyF_iff [()] (by simp), Metric.mem_closure_iff]
    simp only [Formula.holds_imp, Formula.Holds, Expr.eval, Rat.cast_zero, Nat.cast_zero,
      Sum.elim_inl]
    constructor
    · intro u r hr
      exact (insideF_iff atoms bond f full (atoms.head h) D (fun _ => r) hr).mp
        (u (fun _ => r) hr)
    · intro u r hr
      exact (insideF_iff atoms bond f full (atoms.head h) D r hr).mpr (u _ hr)

assert_kernel_only existsF_iff
assert_kernel_only arbitrarilyF_iff
end TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
