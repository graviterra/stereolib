import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import TetraStereo.Combinatorics.UniversalRingBoundaryDecision

/-!
# Which exact metric symmetry profiles occur?

There is one variable block for the centre D and a second block for a
single test table E. All edge locks, all strict cell inequalities and
all symmetry tests refer to that same pair. The placement test in turn
uses just one injective three-dimensional placement for the whole of E.

Elimination leaves only the entries of D free. Thus arbitrary real
centres have a quantifier-free Boolean combination of polynomial
comparisons. Rational squared distances give a Boolean decision. The local version fixes D before varying the radius.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network
open Equiv Set HexagonStrip Universal UniversalStereo Universal.Choice.Orbit
open Universal.Energy.Scale Recover

variable {I : Type} (atoms : List I)

private theorem allPairs (full : ∀ i, i ∈ atoms) : ∀ i, i ∈ atoms.product atoms :=
  fun _ => List.mem_product.mpr ⟨full _,full _⟩

private abbrev Both (I : Type) := (I × I) ⊕ (I × I)

private def cellF : Formula (Both I) :=
  let pairs := atoms.product atoms
  .all pairs fun i => .all pairs fun j =>
    let d : Expr (Both I) := .var (.inr i)
    let e : Expr (Both I) := .var (.inr j)
    let v : Expr (Both I) := .var (.inl i)
    (Formula.eq d e).not.imp (.lt ((v-d)*(v-d)) ((v-e)*(v-e)))

private theorem cellF_iff (full : ∀ i, i ∈ atoms) (D E : Table I) :
    (cellF atoms).Holds (Sum.elim E D) ↔ E ∈ cell D := by
  simp only [cellF, Formula.holds_all, allPairs atoms full, true_implies,
    Formula.holds_imp, Formula.Holds, Expr.eval,
    Sum.elim_inl, Sum.elim_inr, ← sq, sq_lt_sq]
  rfl

variable (bond : I → I → Prop) [DecidableRel bond]

private def lockF : Formula (Both I) :=
  .all atoms fun i => .all atoms fun j =>
    if bond i j then .eq (.var (.inl (i,j))) (.var (.inr (i,j))) else .top

private theorem lockF_iff (full : ∀ i, i ∈ atoms) (D E : Table I) :
    (lockF atoms bond).Holds (Sum.elim E D) ↔ ∀ i j, bond i j → E (i,j) = D (i,j) := by
  simp only [lockF, Formula.holds_all, full, true_implies]
  exact forall_congr' fun i => forall_congr' fun j => by
    by_cases h : bond i j <;> simp [h]

variable [DecidableEq I] (S : Set (Perm I)) [DecidablePred (· ∈ S)]

private def maskF : Formula (I × I) :=
  .all (allPerms atoms) fun g =>
    let fixed : Formula (I × I) :=
      .all atoms fun i => .all atoms fun j => .eq (.var (g i,g j)) (.var (i,j))
    if g ∈ S then fixed else fixed.not

private theorem maskF_iff (full : ∀ i, i ∈ atoms) (E : Table I) :
    (maskF atoms S).Holds E ↔ mask E = S := by
  have h (g : Perm I) : g ∈ allPerms atoms :=
    mem_allPerms atoms g fun i e => (e (full i)).elim
  simp only [maskF, Formula.holds_all, h, true_implies, Set.ext_iff]
  apply forall_congr'
  intro g
  by_cases a : g ∈ S <;> simp [a, mask, Preserved, full]

private def witnessF (key : I) : Formula (Both I) :=
  .and (cellF atoms) (.and ((Decision.feasibleF atoms [] key).rename Sum.inl)
    (.and (lockF atoms bond) ((maskF atoms S).rename Sum.inl)))

private theorem witnessF_iff (full : ∀ i, i ∈ atoms) (key : I) (D E : Table I) :
    (witnessF atoms bond S key).Holds (Sum.elim E D) ↔ E ∈ family bond D ∧ mask E = S := by
  simp only [witnessF, Formula.Holds, cellF_iff atoms full, Formula.holds_rename,
    show Sum.elim E D ∘ Sum.inl = E from rfl, Decision.feasibleF_iff atoms [] full,
    lockF_iff atoms bond full, maskF_iff atoms S full]
  simp [family, Decision.family, Realizes, and_assoc]
  exact fun h _ _ _ _ _ => h

/-- Quantifier-free formula at D for the existence of a table of exact mask S. -/
def profileF : Formula (I × I) :=
  if h : atoms = [] then maskF atoms S else
    someF (atoms.product atoms) (atoms.head h, atoms.head h)
      (witnessF atoms bond S (atoms.head h))

omit [DecidableRel bond] [DecidableEq I] in
private theorem emptyCase (full : ∀ i, i ∈ atoms) (h : atoms = []) (D : Table I) :
    D ∈ family bond D ∧ ∀ E : Table I, E = D := by
  have no (i : I) : False := List.not_mem_nil (h ▸ full i)
  exact ⟨⟨center _, ⟨fun _ => 0, fun i => (no i).elim, funext fun i => (no i.1).elim⟩,
    fun _ _ _ => rfl⟩, fun _ => funext fun i => (no i.1).elim⟩

theorem profileF_iff (full : ∀ i, i ∈ atoms) (D : Table I) :
    (profileF atoms bond S).Holds D ↔ ∃ E ∈ family bond D, mask E = S := by
  unfold profileF
  split
  · rename_i h
    obtain ⟨hd, uniq⟩ := emptyCase atoms bond full h D
    rw [maskF_iff atoms S full]
    exact ⟨fun e => ⟨D,hd,e⟩,fun ⟨E,_,e⟩ => uniq E ▸ e⟩
  rw [someF_iff _ (allPairs atoms full)]
  exact exists_congr fun E => witnessF_iff atoms bond S full _ D E

/-- Rational centres, with arbitrary real placements as possible witnesses. -/
def profileCheck (D : I × I → ℚ) : Bool := (profileF atoms bond S).check D

theorem profileCheck_iff (full : ∀ i, i ∈ atoms) (D : I × I → ℚ) :
    profileCheck atoms bond S D = true ↔
      ∃ E ∈ family bond (fun ij => (D ij : ℝ)), mask E = S := by
  rw [profileCheck, Formula.check_iff, profileF_iff atoms bond S full]

assert_kernel_only profileF_iff
assert_kernel_only profileCheck_iff

private def nearWitnessF (key : I) : Formula (Unit ⊕ (I × I)) :=
  someF (atoms.product atoms) (.inl ())
    (.and ((witnessF atoms bond S key).rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)))
      (ltF (atoms.product atoms) (Sum.inr ∘ Sum.inr) Sum.inl (.var (.inr (.inl ())))))

/-- The same mask occurs at arbitrarily small table distances from D. -/
def germF : Formula (I × I) :=
  if h : atoms = [] then maskF atoms S else
    everyF [()] (atoms.head h, atoms.head h)
      ((Formula.lt 0 (.var (.inl ()))).imp (nearWitnessF atoms bond S (atoms.head h)))

def germCheck (D : I × I → ℚ) : Bool := (germF atoms bond S).check D

variable [Fintype I]

private theorem nearWitnessF_iff (full : ∀ i, i ∈ atoms) (key : I)
    (D : Table I) (r : Unit → ℝ) (hr : 0 < r ()) :
    (nearWitnessF atoms bond S key).Holds (Sum.elim r D) ↔
      ∃ E, (E ∈ family bond D ∧ mask E = S) ∧ dist D E < r () := by
  rw [nearWitnessF, someF_iff _ (allPairs atoms full)]
  apply exists_congr
  intro E
  have u : Sum.elim E (Sum.elim r D) ∘
      Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) = Sum.elim E D := by
    funext x
    cases x <;> rfl
  rw [Formula.Holds, Formula.holds_rename, u, witnessF_iff atoms bond S full,
    ltF_iff _ (allPairs atoms full) _ _
      (Expr.var (Sum.inr (Sum.inl ()) : (I × I) ⊕ (Unit ⊕ (I × I)))) (Sum.elim E (Sum.elim r D)) hr]
  rfl

theorem germF_iff (full : ∀ i, i ∈ atoms) (D : Table I) :
    (germF atoms bond S).Holds D ↔ D ∈ closure {E | E ∈ family bond D ∧ mask E = S} := by
  unfold germF
  split
  · rename_i h
    obtain ⟨hd, uniq⟩ := emptyCase atoms bond full h D
    rw [maskF_iff atoms S full]
    refine ⟨fun e => subset_closure ⟨hd,e⟩, fun c => ?_⟩
    obtain ⟨E,⟨_,e⟩,_⟩ := Metric.mem_closure_iff.mp c 1 one_pos
    exact uniq E ▸ e
  · rename_i h
    rw [everyF_iff [()] (by simp), Metric.mem_closure_iff]
    simp only [Formula.holds_imp, Formula.Holds, Expr.eval, Rat.cast_zero, Nat.cast_zero,
      Sum.elim_inl, mem_setOf_eq]
    constructor
    · intro u r hr
      exact (nearWitnessF_iff atoms bond S full (atoms.head h) D (fun _ => r) hr).mp
        (u (fun _ => r) hr)
    · intro u r hr
      exact (nearWitnessF_iff atoms bond S full (atoms.head h) D r hr).mpr (u _ hr)

theorem germCheck_iff (full : ∀ i, i ∈ atoms) (D : I × I → ℚ) :
    germCheck atoms bond S D = true ↔
      (fun ij => (D ij : ℝ)) ∈ closure {E | E ∈ family bond (fun ij => (D ij : ℝ)) ∧ mask E = S} := by
  rw [germCheck, Formula.check_iff, germF_iff atoms bond S full]

assert_kernel_only germF_iff
assert_kernel_only germCheck_iff

end TetraStereo.Combinatorics.RingBoundary.Network
