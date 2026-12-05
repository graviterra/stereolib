import ReturnDuplicatePriority
import PartnerSortedContexts

/-! Compare the two ways to retain exactly one of a pair of co-located
return copies in a raw ligand arm. Other occurrences are left intact. -/
namespace ReturnDuplicateArm
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open PartnerSortedContexts RingAlkeneSphereAudit ReturnDuplicatePriority
open Rule1bRepresentedProfileFidelity
open private singleton stack from TetraStereo.Engine.RingRationalLigand

abbrev Context := List (ℚ × List Table)

def fill : Context → Table → Table
  | [],t => t
  | (z,others)::xs,t => stack z (fill xs t :: others)

private theorem lift_strict (c : Context) {marker d a b} (h : FirstGreater marker d a b) :
    FirstGreater marker (d+c.length) (fill c a) (fill c b) := by
  induction c with
  | nil => exact h
  | cons p cs ih =>
    simpa [fill,Nat.add_assoc] using ih.parent p.1 (List.Perm.refl (p.2.map (List.take (d+cs.length+1))))

private theorem decision {z d a b} (h : FirstGreater z d a b) : scan a b = .first d true := by
  have pre := prefixes a b d
  rw [h.earlier,show compareTable (b.take d) (b.take d) = .eq from (compareSparseCanonicalLayers_rat_eq_iff _ _).mpr rfl] at pre
  have next := (prefixes a b (d+1)).symm.trans h.ordered
  cases hit : scan a b with
  | tied => simp [hit,Decision.through] at next
  | first k l =>
    rw [hit] at pre next
    simp only [Decision.through] at pre next
    split at next <;> simp_all
    omega

/-- Under arbitrary levels of ranked siblings, the larger single surviving
atomic label wins exactly at its distance from the ligand root (one-based
sphere `c.length + 1`). Every preceding addressed row ties. -/
theorem strict (c : Context) (x y : ℚ) (wins : compareRule1aValue x y = .gt) :
    scan (fill c (singleton x)) (fill c (singleton y)) = .first c.length true := by
  have diff : x ≠ y := by
    rintro rfl
    rw [(compareRule1aValue_eq_iff _ _).mpr rfl] at wins
    contradiction
  have leaf := halo_pair 0 x y wins diff
  simpa using decision (lift_strict c leaf)

structure Site where
  above : Context
  parentLabel : ℚ
  siblings : List Table
  piLabel : ℚ
  closureLabel : ℚ

def Site.one (s : Site) (z : ℚ) : Table :=
  fill (s.above ++ [(s.parentLabel,s.siblings)]) (singleton z)

def Site.both (s : Site) : Table :=
  fill s.above (stack s.parentLabel (singleton s.piLabel :: singleton s.closureLabel :: s.siblings))

private def uniqueChild? (cs : List CanonicalBranchNode) (v : Nat) : Option CanonicalBranchNode :=
  match cs.filter (fun u => u.atom == v && !u.forcedLeaf) with
  | [u] => some u
  | _ => none

/-- Walk one path of real children in the addressed digraph. Every
off-path branch supplies its own complete rows. -/
def capture? (m : RawMolecule) (a : Nat) (n : CanonicalBranchNode) : List Nat → Option Site
  | [] => do
    let cs := m.canonicalChildren n
    let x := piCopy n a
    let y := closure n a
    guard (cs.count x == 1 && cs.count y == 1 && cs.length ≤ authoritativeChildSlots)
    let others ← ((cs.erase x).erase y).mapM (RingCompleteAtomicRows.rows? m representedRule1bObservation (m.atomCount+1))
    let parent ← m.canonicalRule1aLabelAuthoritative? n
    let px ← m.canonicalRule1aLabelAuthoritative? x
    let cy ← m.canonicalRule1aLabelAuthoritative? y
    return ⟨[],canonicalLabelValue parent,others,canonicalLabelValue px,canonicalLabelValue cy⟩
  | v::vs => do
    let cs := m.canonicalChildren n
    guard (cs.length ≤ authoritativeChildSlots)
    let child ← uniqueChild? cs v
    let others ← (cs.erase child).mapM (RingCompleteAtomicRows.rows? m representedRule1bObservation (m.atomCount+1))
    let parent ← m.canonicalRule1aLabelAuthoritative? n
    let s ← capture? m a child vs
    return {s with above := (canonicalLabelValue parent,others) :: s.above}

theorem captured_depth {m a n path s} (ok : capture? m a n path = some s) : s.above.length = path.length := by
  induction path generalizing n s with
  | nil =>
    simp only [capture?,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
    rfl
  | cons v vs ih =>
    simp only [capture?,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,_,_,_,_,_,_,_,t,hit,rfl⟩ := ok
    simpa using congrArg Nat.succ (ih hit)

/-- An observed path in the raw graph supplies the displacement.
The attachment atom is sphere I and the returned copy follows the last
real atom on the path. Either replacement may be the larger one. -/
theorem capture_strict {m a n path s} (ok : capture? m a n path = some s)
    {x y : ℚ} (wins : compareRule1aValue x y = .gt) :
    scan (s.one x) (s.one y) = .first (path.length+1) true := by
  simpa [Site.one,captured_depth ok] using strict (s.above ++ [(s.parentLabel,s.siblings)]) x y wins

theorem capture_tied (s : Site) (equal : s.piLabel = s.closureLabel) :
    scan (s.one s.piLabel) (s.one s.closureLabel) = .tied := by
  rw [equal]
  have h := full (s.one s.closureLabel) (s.one s.closureLabel)
  rw [show compareTable _ _ = .eq from (compareSparseCanonicalLayers_rat_eq_iff _ _).mpr rfl] at h
  cases he : scan _ _ with
  | tied => rfl
  | first k b => cases b <;> simp [he,Decision.sign] at h

end ReturnDuplicateArm
assert_kernel_only ReturnDuplicateArm.strict
assert_kernel_only ReturnDuplicateArm.captured_depth
assert_kernel_only ReturnDuplicateArm.capture_strict
assert_kernel_only ReturnDuplicateArm.capture_tied
