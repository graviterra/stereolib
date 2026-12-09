import TetraStereo.Engine.RingMancudeConstitution

namespace BalancedIsotopePairing

/-- a,b form the first row and c,d the second. Entries can be entire isotope words. -/
structure Pattern (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq

def Pattern.reindex (p : Pattern α) (swapL swapR : Bool) : Pattern α :=
  match swapL, swapR with
  | false,false => p
  | true,false => ⟨p.c,p.d,p.a,p.b⟩
  | false,true => ⟨p.b,p.a,p.d,p.c⟩
  | true,true => ⟨p.d,p.c,p.b,p.a⟩

def Pattern.checker (p : Pattern α) : Prop := p.a = p.d ∧ p.b = p.c ∧ p.a ≠ p.b

/-- Exactly the checkerboards admit a simultaneous swap while forbidding both single swaps. -/
theorem coupled_iff (p : Pattern α) :
    (p.reindex true true = p ∧ p.reindex true false ≠ p ∧ p.reindex false true ≠ p) ↔
      p.checker := by
  cases p
  simp [Pattern.reindex, Pattern.checker, Pattern.mk.injEq]
  grind

def Pattern.rowTie (p : Pattern α) : Prop :=
  (p.a = p.c ∧ p.b = p.d) ∨ (p.a = p.d ∧ p.b = p.c)
def Pattern.colTie (p : Pattern α) : Prop :=
  (p.a = p.b ∧ p.c = p.d) ∨ (p.a = p.d ∧ p.b = p.c)

/-- Tie at either end with no one-sided symmetry is precisely the hidden case. -/
theorem hidden_iff (p : Pattern α) :
    ((p.rowTie ∨ p.colTie) ∧ p.reindex true false ≠ p ∧ p.reindex false true ≠ p) ↔
      p.checker := by
  cases p
  simp [Pattern.reindex, Pattern.rowTie, Pattern.colTie, Pattern.checker, Pattern.mk.injEq]
  grind

/-- An odd number of marks rules out either isotope tie, for arbitrary words. -/
theorem odd_marks_rank_both (p : Pattern α) (weight : α → Nat)
    (odd : (weight p.a + weight p.b + weight p.c + weight p.d) % 2 = 1) :
    ¬ p.rowTie ∧ ¬ p.colTie := by
  rcases p with ⟨a,b,c,d⟩
  change (weight a + weight b + weight c + weight d) % 2 = 1 at odd
  simp only [Pattern.rowTie, Pattern.colTie]
  constructor <;> rintro (⟨h1,h2⟩ | ⟨h1,h2⟩) <;> subst_vars <;> omega

/-- Numbering the two distinct word values by increasing rank is sufficient here. -/
def heavyCis (p : Pattern Nat) (diagCis : Bool) : Bool := (decide (p.a > p.b)) == diagCis

theorem heavyCis_invariant (p : Pattern Nat) (hc : p.checker) (face l r : Bool) :
    heavyCis (p.reindex l r) (xor (xor face l) r) = heavyCis p face := by
  rcases p with ⟨a,b,c,d⟩
  change a = d ∧ b = c ∧ a ≠ b at hc
  obtain ⟨had,hbc,h⟩ := hc
  subst d
  subst c
  rcases lt_or_gt_of_ne h with hab | hba
  · have hba : ¬ b < a := by omega
    cases face <;> cases l <;> cases r <;> simp [heavyCis, Pattern.reindex, hab, hba]
  · have hab : ¬ a < b := by omega
    cases face <;> cases l <;> cases r <;> simp [heavyCis, Pattern.reindex, hab, hba]

assert_kernel_only coupled_iff
assert_kernel_only hidden_iff
assert_kernel_only odd_marks_rank_both
assert_kernel_only heavyCis_invariant

/-- Junction signs use the local neighbor order H, tail, arc to port 0, arc to port 1.
    Exchanging the far ports transposes the last two neighbors. -/
structure Junctions where
  left : Bool → Bool
  right : Bool → Bool

def Junctions.preserved (j : Junctions) (l r : Bool) : Prop :=
  (∀ i, j.left (xor i l) = xor (j.left i) r) ∧
  (∀ i, j.right (xor i r) = xor (j.right i) l)

/-- A checkerboard with oriented tetrahedra retains its coupled symmetry
    exactly when the two junction hands at each end oppose one another. -/
theorem oriented_coupling_iff (p : Pattern α) (hc : p.checker) (j : Junctions) :
    (∃ l r, (l = true ∨ r = true) ∧ p.reindex l r = p ∧ j.preserved l r) ↔
      j.left false ≠ j.left true ∧ j.right false ≠ j.right true := by
  obtain ⟨both, noL, noR⟩ := (coupled_iff p).mpr hc
  have rev : j.preserved true true ↔
      j.left false ≠ j.left true ∧ j.right false ≠ j.right true := by
    simp only [Junctions.preserved, Bool.forall_bool, Bool.false_xor, Bool.true_xor, Bool.not_true]
    cases j.left false <;> cases j.left true <;>
      cases j.right false <;> cases j.right true <;> decide
  constructor
  · rintro ⟨l,r,h,fix,signs⟩
    cases l <;> cases r <;> simp_all
  · intro h
    exact ⟨true,true,Or.inl rfl,both,rev.mpr h⟩

assert_kernel_only oriented_coupling_iff

/-- Reflection changes every junction sign and retains the alkene frame. -/
def Junctions.matches (j : Junctions) (l r mirror : Bool) : Prop :=
  (∀ i, j.left (xor i l) = xor (xor (j.left i) r) mirror) ∧
  (∀ i, j.right (xor i r) = xor (xor (j.right i) l) mirror)

/-- Without isotope restrictions, exactly the frame-reversing permutations
    carry this junction configuration into its mirror. -/
theorem opposing_matches (j : Junctions) (hl : j.left false ≠ j.left true)
    (hr : j.right false ≠ j.right true) (l r mirror : Bool) :
    j.matches l r mirror ↔ xor l r = mirror := by
  cases l <;> cases r <;> cases mirror <;>
    simp_all [Junctions.matches, Bool.forall_bool] <;> grind

/-- Restoring the checkerboard forbids both a frame change and a mirror change.
    The two frames and their reflected forms give four distinct stereographs. -/
theorem checker_preserves_frame_and_hand (p : Pattern α) (hc : p.checker)
    (j : Junctions) (hl : j.left false ≠ j.left true) (hr : j.right false ≠ j.right true)
    (l r mirror : Bool) (fix : p.reindex l r = p) (hj : j.matches l r mirror) :
    xor l r = false ∧ mirror = false := by
  obtain ⟨_,noL,noR⟩ := (coupled_iff p).mpr hc
  have hm := (opposing_matches j hl hr l r mirror).mp hj
  cases l <;> cases r <;> simp_all

assert_kernel_only opposing_matches
assert_kernel_only checker_preserves_frame_and_hand

open TetraStereo.OneCenter TetraStereo.Engine

/-- Three-bond arcs, three-bond left tails, four-bond right tails. Marks are actual atoms. -/
private def molecule (marks : List Nat) : RawMolecule :=
  let path (s e : Nat) (inside : List Nat) : List RawBond :=
    let xs := [s] ++ inside ++ [e]
    (xs.zip xs.tail).map fun (i,j) => (⟨i,j,.single⟩ : RawBond)
  let tails := path 0 2 [6,7] ++ path 0 3 [8,9] ++ path 1 4 [10,11,12] ++ path 1 5 [13,14,15]
  let arcs := path 2 4 [16,17] ++ path 2 5 [18,19] ++ path 3 4 [20,21] ++ path 3 5 [22,23]
  let atoms := (List.range 24).map fun i =>
    if marks.contains i then ({element := .C, isotope? := some 13} : AtomSpec) else .aliphatic .C
  ({atoms,bonds := [⟨0,1,.double⟩] ++ tails ++ arcs} : RawMolecule).withExplicitHydrogens

private def verify (marks : List Nat) (l r : Ordering) : IO Unit := do
  let some x := RingMancudeConstitution.prepare? (molecule marks) | throw (IO.userError "input")
  for hist in [[0],[1,0]] do
    unless x.rank? hist 6 8 == some l do throw (IO.userError s!"left {marks}")
  for hist in [[1],[0,1]] do
    unless x.rank? hist 10 13 == some r do throw (IO.userError s!"right {marks}")
  IO.println s!"{marks}: {repr l}, {repr r}"

#eval show IO Unit from do
  verify [16,22] .eq .eq        -- diagonal 10, off-diagonal 00
  verify [16,20] .eq .gt        -- first column marked
  verify [16] .gt .gt
  verify [18,19,20,22] .lt .lt -- 00/11 versus 10/10: whole-word priority would reverse the left end

end BalancedIsotopePairing
