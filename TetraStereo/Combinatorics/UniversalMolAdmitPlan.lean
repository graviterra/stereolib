import TetraStereo.Combinatorics.UniversalMolDirectionQuery

/-!
# Geometry policies as finite inputs

Use preloaded random-access arrays. An explicit pair entry takes priority
over the band indexed by bond order (zero for nonbonds). Missing entries
in both tables mean no distance bound. An optional list of typed rows
declares the expected number of sites after hydrogen expansion.
The pair compiler visits each i < j once. Store the override at
byPair[i][j] in expanded atom order. The lower triangle is ignored.

For each fixed graph these data can express every instance of the earlier
higher-order policy interface. The representation theorem does not charge
or bound the cost of obtaining scientific data from an outside procedure.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
open OneCenter MolQuery

structure Plan where
  byOrder : Array Band := #[]
  byPair : Array (Array (Option Band)) := #[]
  extra : Option (Σ n, List (Constraint (Fin n))) := none

namespace Plan
variable (d : Plan) (m : RawMolecule)

def law : MolPairs.Law := fun i j order =>
  let fallback := d.byOrder[order]?.getD {}
  ((d.byPair[i]?.getD #[])[j]?.getD none).getD fallback

def attach (n : ℕ) : Option (List (Constraint (Fin n))) :=
  match d.extra with
  | none => some []
  | some ⟨k,cs⟩ => if e : k = n then some (e ▸ cs) else none

def policy : Policy where
  law _ := d.law
  extra g := (d.attach g.atomCount).getD []

def Compatible (n : ℕ) := ∀ k cs, d.extra = some ⟨k,cs⟩ → k = n

theorem compatible_iff (n : ℕ) : (d.attach n).isSome = true ↔ d.Compatible n := by
  cases e : d.extra with
  | none => simp [attach,Compatible,e]
  | some q =>
    obtain ⟨k,cs⟩ := q
    by_cases h : k = n
    · subst k
      simp [attach,Compatible,e]
      exact fun k _ he _ => he.symm
    · simp [attach,Compatible,e,h]

def snapshot (s : Policy) : Plan where
  byPair := Array.ofFn fun i : Fin m.atomCount =>
    Array.ofFn fun j : Fin m.atomCount => some (s.law m i j (m.bondOrder i j))
  extra := some ⟨m.atomCount,s.extra m⟩

theorem snapshot_law (s : Policy) (i j : Fin m.atomCount) :
    (snapshot m s).law i j (m.bondOrder i j) = s.law m i j (m.bondOrder i j) := by
  simp [law,snapshot,i.isLt,j.isLt]

theorem snapshot_rows (s : Policy) :
    (snapshot m s).attach m.atomCount = some (s.extra m) := by
  simp [attach,snapshot]

theorem snapshot_compatible (s : Policy) : (snapshot m s).Compatible m.atomCount := by
  rw [← compatible_iff,snapshot_rows]
  rfl

theorem snapshot_pose (s : Policy) (c : Cert) (strict : Bool) (p : PointMap (expanded c)) :
    MolDirection.SourcePose c (snapshot (expanded c) s).policy strict p ↔
      MolDirection.SourcePose c s strict p := by
  simp only [MolDirection.SourcePose,SourcePose,policy,MolPairs.Holds,snapshot_rows,
    Option.getD_some,snapshot_law]

assert_kernel_only compatible_iff
assert_kernel_only snapshot_law
assert_kernel_only snapshot_rows
assert_kernel_only snapshot_compatible
assert_kernel_only snapshot_pose
end Plan
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
