import TetraStereo.Combinatorics.UniversalRingBoundaryMetric
import TetraStereo.Combinatorics.UniversalEnergyScaleSyntax
import TetraStereo.Combinatorics.UniversalShape

/-!
# Exact decisions about newly acquired ring symmetries

Project the common Cartesian realization to a labelled distance table
before taking closures. For one fixed allowed permutation, require a
realizable table breaking that symmetry in every positive radius.
Both feasibility and the limit test use the supplied constraints.
Only the table must converge. A particular choice of Cartesian lift
need not converge, and the feasible set need not be closed.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Decision
open Set Equiv Universal UniversalStereo Universal.Choice.Orbit Universal.Energy.Scale

section Closure
variable {α : Type} [DecidableEq α] (xs : List α) (f : Formula α)

/-- Alternative assignments to the same coordinates within one
strictly positive sup distance, with a fresh name for the radius. -/
private def nearF : Formula (Unit ⊕ α) :=
  someF xs (.inl ()) (.and (f.rename Sum.inl)
    (ltF xs (Sum.inr ∘ Sum.inr) Sum.inl (.var (.inr (.inl ())))))

def closureF (key : α) : Formula α :=
  everyF [()] key ((Formula.lt 0 (.var (.inl ()))).imp (nearF xs f))

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

private theorem nearF_iff (D : α → ℝ) (r : Unit → ℝ) (hr : 0 < r ()) :
    (nearF xs f).Holds (Sum.elim r D) ↔ ∃ E, f.Holds E ∧ dist D E < r () := by
  rw [nearF,someF_iff _ full]
  apply exists_congr
  intro E
  rw [Formula.Holds,Formula.holds_rename,
    ltF_iff xs full _ _ (Expr.var (Sum.inr (Sum.inl ()) : α ⊕ (Unit ⊕ α))) (Sum.elim E (Sum.elim r D)) hr]
  rfl

theorem closureF_iff (key : α) (D : α → ℝ) :
    (closureF xs f key).Holds D ↔ D ∈ closure {E | f.Holds E} := by
  rw [closureF,everyF_iff [()] (by simp),Metric.mem_closure_iff]
  simp only [Formula.holds_imp,Formula.Holds,Expr.eval,Rat.cast_zero,Nat.cast_zero,Sum.elim_inl,
    mem_setOf_eq]
  constructor
  · intro h r hr
    exact (nearF_iff xs f full D (fun _ => r) hr).mp (h (fun _ => r) hr)
  · intro h r hr
    exact (nearF_iff xs f full D r hr).mpr (h _ hr)

assert_kernel_only closureF_iff
end Closure

variable {I : Type} (atoms : List I) (m : Marking I) (cs : List (Constraint I))

/-- The full feasible family, including injectivity and all constraints. -/
def family : Set (Table I) := table '' {p | Realizes cs p}

private theorem pairs_full (full : ∀ i, i ∈ atoms) : ∀ x, x ∈ atoms.product atoms :=
  fun _ => List.mem_product.mpr ⟨full _,full _⟩

private def fixedF (g : Perm I) : Formula (I × I) :=
  .all atoms fun i => .all atoms fun j => .eq (.var (g i,g j)) (.var (i,j))

private theorem fixedF_iff (full : ∀ i, i ∈ atoms) (g : Perm I) (D : Table I) :
    (fixedF atoms g).Holds D ↔ Preserved D g := by
  simp [fixedF,Preserved,full]

variable [DecidableEq I]

/-- Eliminate one block for a whole placement, keeping the report
variables disjoint from all Cartesian variable names. -/
def feasibleF (key : I) : Formula (I × I) :=
  someF (coordinates atoms) (key,key)
    (.and ((compile atoms cs).rename Sum.inl) (.all atoms fun i => .all atoms fun j =>
      .eq ((pairSquare i j).rename Sum.inl) (.var (.inr (i,j)))))

private theorem feasible_body (full : ∀ i, i ∈ atoms) (ρ : Coord I → ℝ) (D : Table I) :
    (Formula.and ((compile atoms cs).rename (Sum.inl : Coord I → Coord I ⊕ (I × I)))
      (.all atoms fun i => .all atoms fun j =>
        .eq ((pairSquare i j).rename Sum.inl) (.var (.inr (i,j))))).Holds (Sum.elim ρ D) ↔
      Realizes cs (decode ρ) ∧ table (decode ρ) = D := by
  simp only [Formula.Holds,Formula.holds_rename,Formula.holds_all,full,true_implies,
    Expr.eval_rename,Expr.eval,Sum.elim_inr,
    show Sum.elim ρ D ∘ Sum.inl = ρ from rfl,eval_pairSquare,compile_iff _ _ _ full]
  apply and_congr_right
  intro _
  exact ⟨fun h => funext fun ij => h ij.1 ij.2,fun h i j => congrFun h (i,j)⟩

theorem feasibleF_iff (full : ∀ i, i ∈ atoms) (key : I) (D : Table I) :
    (feasibleF atoms cs key).Holds D ↔ D ∈ family cs := by
  rw [feasibleF,someF_iff _ (covers_coordinates atoms full)]
  simp only [feasible_body atoms cs full]
  constructor
  · rintro ⟨ρ,h,e⟩
    exact ⟨decode ρ,h,e⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨encode p,by rwa [decode_encode],by rw [decode_encode]⟩

assert_kernel_only feasibleF_iff

private def changeF (key : I) (g : Perm I) : Formula (I × I) :=
  .and (fixedF atoms g)
    (closureF (atoms.product atoms) ((feasibleF atoms cs key).and (fixedF atoms g).not) (key,key))

/-- The covering list supplies a filler name. The empty list needs no
filler, since the empty site set has no symmetry that can break. -/
def emergeF : Formula (I × I) :=
  if h : atoms = [] then .bot else
  .and (feasibleF atoms cs (atoms.head h))
    (.any (perms atoms m) (changeF atoms cs (atoms.head h)))

def check (D : I × I → ℚ) : Bool :=
  (emergeF atoms m cs).check D

def existsCheck : Bool := decideSat (atoms.product atoms) (emergeF atoms m cs)

variable [Fintype I] (full : ∀ i, i ∈ atoms)
include full

private theorem changeF_iff (key : I) (g : Perm I) (D : family cs) :
    (changeF atoms cs key g).Holds D.val ↔
      Preserved D.val g ∧ D ∈ closure {E : family cs | ¬ Preserved E.val g} := by
  rw [changeF,Formula.Holds,fixedF_iff atoms full,closureF_iff _ _ (pairs_full atoms full),
    closure_subtype]
  have eq : {E : Table I | ((feasibleF atoms cs key).and (fixedF atoms g).not).Holds E} =
      Subtype.val '' {E : family cs | ¬ Preserved E.val g} := by
    ext E
    simp only [mem_setOf_eq,Formula.Holds,feasibleF_iff atoms cs full,fixedF_iff atoms full]
    constructor
    · rintro ⟨he,ne⟩
      exact ⟨⟨E,he⟩,ne,rfl⟩
    · rintro ⟨e,ne,rfl⟩
      exact ⟨e.property,ne⟩
  rw [eq]

/-- A formula in the original table variables. Every accepted limit
is itself feasible, including in the presence of strict constraints. -/
theorem emergeF_iff (D : Table I) :
    (emergeF atoms m cs).Holds D ↔ ∃ h : D ∈ family cs, Emerges m (family cs) ⟨D,h⟩ := by
  unfold emergeF
  split
  · rename_i h
    refine ⟨False.elim,?_⟩
    rintro ⟨hd,he⟩
    obtain ⟨g,_,ne,_⟩ := emerges_symmetric m _ _ he
    exact ne (Equiv.ext fun i => (List.not_mem_nil (h ▸ full i)).elim)
  · rename_i h
    simp only [Formula.Holds,feasibleF_iff atoms cs full,Formula.holds_any,mem_perms full]
    constructor
    · rintro ⟨hd,g,hg,hc⟩
      exact ⟨hd,g,hg,(changeF_iff atoms cs full (atoms.head h) g ⟨D,hd⟩).mp hc⟩
    · rintro ⟨hd,g,hg,hc⟩
      exact ⟨hd,g,hg,(changeF_iff atoms cs full (atoms.head h) g ⟨D,hd⟩).mpr hc⟩

/-- Exact rational report check with real-valued realizations and
perturbations. The input is a table of squared distances. -/
theorem check_iff (D : I × I → ℚ) :
    check atoms m cs D = true ↔
      ∃ h : (fun ij => (D ij : ℝ)) ∈ family cs,
        Emerges m (family cs) ⟨_,h⟩ := by
  rw [check,Formula.check_iff,emergeF_iff atoms m cs full]

/-- Existence over the entire real image, without a supplied report. -/
theorem exists_iff :
    existsCheck atoms m cs = true ↔ ∃ D : family cs, Emerges m (family cs) D := by
  rw [existsCheck,decideSat_iff _ _ (pairs_full atoms full),Formula.Sat]
  simp only [emergeF_iff atoms m cs full]
  exact ⟨fun ⟨D,hd,he⟩ => ⟨⟨D,hd⟩,he⟩,fun ⟨D,he⟩ => ⟨D.val,D.property,he⟩⟩

theorem exists_frontier_iff :
    existsCheck atoms m cs = true ↔
      ∃ D : family cs, D ∈ frontier (below (fixes m (family cs)) (fixes m (family cs) D).card) := by
  rw [exists_iff atoms m cs full]
  exact exists_congr fun D => (boundary_iff m (family cs) D).symm

assert_kernel_only emergeF_iff
assert_kernel_only check_iff
assert_kernel_only exists_iff
assert_kernel_only exists_frontier_iff

end TetraStereo.Combinatorics.RingBoundary.Decision

